// =============================================
//  MiniWar — game.js
//  Pure JS canvas RTS with A*, BFS & Greedy AI
// =============================================

"use strict";

// ─── Constants ──────────────────────────────
const GRID_COLS     = 32;        // number of grid columns
const GRID_ROWS     = 18;        // number of grid rows
const CORE_MAX_HP   = 500;
const GOLD_PER_SEC  = 12;        // passive gold income
const STARTING_GOLD = 100;

// Unit stat definitions
const UNIT_DEFS = {
    swordsman: { hp: 100, atk: 15, speed: 1.6, range: 28,  cost: 50,  atkSpeed: 0.8, radius: 8,  color: null },
    archer:    { hp:  60, atk: 12, speed: 1.3, range: 130,  cost: 40,  atkSpeed: 1.0, radius: 7,  color: null },
    tank:      { hp: 200, atk: 20, speed: 0.7, range: 32,  cost: 80,  atkSpeed: 0.6, radius: 10, color: null }
};

// Colors per team
const TEAM_COLORS = {
    player: { primary: "#3b82f6", light: "#93c5fd", dark: "#1e40af", glow: "rgba(59,130,246,0.35)" },
    enemy:  { primary: "#ef4444", light: "#fca5a5", dark: "#991b1b", glow: "rgba(239,68,68,0.35)" }
};

// ─── Canvas & DOM Setup ─────────────────────
const canvas   = document.getElementById("game-canvas");
const ctx      = canvas.getContext("2d");

// HUD elements
const goldAmountEl      = document.getElementById("gold-amount");
const playerHpBar       = document.getElementById("player-core-hp-bar");
const playerHpText      = document.getElementById("player-core-hp-text");
const enemyHpBar        = document.getElementById("enemy-core-hp-bar");
const enemyHpText       = document.getElementById("enemy-core-hp-text");
const gameOverOverlay   = document.getElementById("game-over-overlay");
const gameOverTitle     = document.getElementById("game-over-title");
const gameOverMessage   = document.getElementById("game-over-message");

// Buttons
const btnSwordsman = document.getElementById("btn-swordsman");
const btnArcher    = document.getElementById("btn-archer");
const btnTank      = document.getElementById("btn-tank");
const btnRestart   = document.getElementById("btn-restart");

// ─── Game State ─────────────────────────────
let cellW, cellH;          // pixel size of one grid cell
let grid;                  // 2D obstacle grid (0 = walkable, 1 = wall)
let units       = [];      // all active units
let particles   = [];      // visual particles
let playerGold  = STARTING_GOLD;
let playerCoreHp = CORE_MAX_HP;
let enemyCoreHp  = CORE_MAX_HP;
let gameOver     = false;
let lastTime     = 0;
let enemyAiTimer = 0;      // seconds until next enemy spawn decision
let goldTimer    = 0;       // accumulator for gold income

// Core positions (grid coords) — set in initMap()
let playerCorePos = { col: 1,  row: 0 };
let enemyCorePos  = { col: 30, row: 0 };

// ─── Resize Canvas ──────────────────────────
function resizeCanvas() {
    const container = document.getElementById("game-container");
    // canvas fills the flex space between HUD and controls
    canvas.width  = canvas.clientWidth;
    canvas.height = canvas.clientHeight;
    cellW = canvas.width  / GRID_COLS;
    cellH = canvas.height / GRID_ROWS;
}

window.addEventListener("resize", resizeCanvas);

// ─── Map / Grid ─────────────────────────────
/**
 * Build the obstacle grid.  0 = walkable, 1 = wall.
 * Walls create chokepoints so A* pathfinding is meaningful.
 */
function initMap() {
    grid = [];
    for (let r = 0; r < GRID_ROWS; r++) {
        grid[r] = [];
        for (let c = 0; c < GRID_COLS; c++) {
            grid[r][c] = 0;
        }
    }

    // Place some wall clusters to create interesting pathfinding
    // Vertical wall near center-left
    for (let r = 2; r <= 7; r++)  grid[r][10] = 1;
    for (let r = 10; r <= 15; r++) grid[r][10] = 1;

    // Vertical wall near center-right
    for (let r = 2; r <= 7; r++)  grid[r][21] = 1;
    for (let r = 10; r <= 15; r++) grid[r][21] = 1;

    // Horizontal wall mid-top
    for (let c = 13; c <= 18; c++) grid[5][c] = 1;

    // Horizontal wall mid-bottom
    for (let c = 13; c <= 18; c++) grid[12][c] = 1;

    // Core positions
    playerCorePos = { col: 2,  row: Math.floor(GRID_ROWS / 2) };
    enemyCorePos  = { col: GRID_COLS - 3, row: Math.floor(GRID_ROWS / 2) };
}

// Convert grid coords → pixel center
function gridToPixel(col, row) {
    return { x: (col + 0.5) * cellW, y: (row + 0.5) * cellH };
}

// Convert pixel → grid coords
function pixelToGrid(x, y) {
    return { col: Math.floor(x / cellW), row: Math.floor(y / cellH) };
}

// ─── A* Pathfinding ─────────────────────────
/**
 * A* search on the grid from (startCol,startRow) to (endCol,endRow).
 * Returns an array of {col,row} waypoints, or [] if no path.
 * Uses Manhattan distance as heuristic.
 */
function aStarPath(startCol, startRow, endCol, endRow) {
    // Clamp to grid
    startCol = Math.max(0, Math.min(GRID_COLS - 1, startCol));
    startRow = Math.max(0, Math.min(GRID_ROWS - 1, startRow));
    endCol   = Math.max(0, Math.min(GRID_COLS - 1, endCol));
    endRow   = Math.max(0, Math.min(GRID_ROWS - 1, endRow));

    const openSet  = [];   // nodes to evaluate
    const closedSet = new Set();
    const cameFrom = {};   // parent pointers
    const gScore   = {};   // cost from start
    const fScore   = {};   // g + heuristic

    const key = (c, r) => `${c},${r}`;
    const heuristic = (c, r) => Math.abs(c - endCol) + Math.abs(r - endRow);

    const startKey = key(startCol, startRow);
    gScore[startKey] = 0;
    fScore[startKey] = heuristic(startCol, startRow);
    openSet.push({ col: startCol, row: startRow, f: fScore[startKey] });

    // 8 directions (including diagonals)
    const dirs = [
        { dc: 0, dr: -1 }, { dc: 0, dr: 1 }, { dc: -1, dr: 0 }, { dc: 1, dr: 0 },
        { dc: -1, dr: -1 }, { dc: 1, dr: -1 }, { dc: -1, dr: 1 }, { dc: 1, dr: 1 }
    ];

    while (openSet.length > 0) {
        // Pick node with lowest f
        openSet.sort((a, b) => a.f - b.f);
        const current = openSet.shift();
        const curKey  = key(current.col, current.row);

        if (current.col === endCol && current.row === endRow) {
            // Reconstruct path
            const path = [];
            let k = curKey;
            while (k) {
                const [cc, cr] = k.split(",").map(Number);
                path.unshift({ col: cc, row: cr });
                k = cameFrom[k];
            }
            return path;
        }

        closedSet.add(curKey);

        for (const d of dirs) {
            const nc = current.col + d.dc;
            const nr = current.row + d.dr;
            if (nc < 0 || nc >= GRID_COLS || nr < 0 || nr >= GRID_ROWS) continue;
            if (grid[nr][nc] === 1) continue;  // wall

            const nKey = key(nc, nr);
            if (closedSet.has(nKey)) continue;

            // Diagonal movement costs more (√2 ≈ 1.41)
            const moveCost = (d.dc !== 0 && d.dr !== 0) ? 1.41 : 1;
            const tentG = (gScore[curKey] || 0) + moveCost;

            if (tentG < (gScore[nKey] ?? Infinity)) {
                cameFrom[nKey] = curKey;
                gScore[nKey]   = tentG;
                fScore[nKey]   = tentG + heuristic(nc, nr);

                // Add to open set if not already there
                if (!openSet.find(n => n.col === nc && n.row === nr)) {
                    openSet.push({ col: nc, row: nr, f: fScore[nKey] });
                }
            }
        }
    }
    return []; // no path found
}

// ─── BFS Pathfinding (used by enemy units) ──
/**
 * Breadth-First Search — simpler pathfinding for enemy units.
 * Returns array of {col, row} from start to end.
 */
function bfsPath(startCol, startRow, endCol, endRow) {
    startCol = Math.max(0, Math.min(GRID_COLS - 1, startCol));
    startRow = Math.max(0, Math.min(GRID_ROWS - 1, startRow));
    endCol   = Math.max(0, Math.min(GRID_COLS - 1, endCol));
    endRow   = Math.max(0, Math.min(GRID_ROWS - 1, endRow));

    const key = (c, r) => `${c},${r}`;
    const queue    = [{ col: startCol, row: startRow }];
    const visited  = new Set([key(startCol, startRow)]);
    const cameFrom = {};

    const dirs = [
        { dc: 0, dr: -1 }, { dc: 0, dr: 1 }, { dc: -1, dr: 0 }, { dc: 1, dr: 0 }
    ];

    while (queue.length > 0) {
        const current = queue.shift();
        if (current.col === endCol && current.row === endRow) {
            const path = [];
            let k = key(current.col, current.row);
            while (k) {
                const [cc, cr] = k.split(",").map(Number);
                path.unshift({ col: cc, row: cr });
                k = cameFrom[k];
            }
            return path;
        }

        for (const d of dirs) {
            const nc = current.col + d.dc;
            const nr = current.row + d.dr;
            if (nc < 0 || nc >= GRID_COLS || nr < 0 || nr >= GRID_ROWS) continue;
            if (grid[nr][nc] === 1) continue;
            const nk = key(nc, nr);
            if (visited.has(nk)) continue;
            visited.add(nk);
            cameFrom[nk] = key(current.col, current.row);
            queue.push({ col: nc, row: nr });
        }
    }
    return [];
}

// ─── Unit Class ─────────────────────────────
class Unit {
    /**
     * @param {string} type      - "swordsman", "archer", or "tank"
     * @param {string} team      - "player" or "enemy"
     * @param {number} x         - starting pixel x
     * @param {number} y         - starting pixel y
     */
    constructor(type, team, x, y) {
        const def       = UNIT_DEFS[type];
        this.type       = type;
        this.team       = team;
        this.x          = x;
        this.y          = y;
        this.hp         = def.hp;
        this.maxHp      = def.hp;
        this.atk        = def.atk;
        this.speed      = def.speed;
        this.range      = def.range;
        this.atkSpeed   = def.atkSpeed;
        this.radius     = def.radius;
        this.atkCooldown = 0;       // seconds until can attack again
        this.path       = [];       // array of {col,row} waypoints
        this.pathIdx    = 0;        // current waypoint index
        this.target     = null;     // enemy unit being targeted
        this.alive      = true;
        this.flashTimer = 0;        // for hit flash effect
        this.wobble     = 0;        // animation wobble

        // Compute initial path
        this.computePath();
    }

    /** Compute path from current position to the enemy core. */
    computePath() {
        const g = pixelToGrid(this.x, this.y);
        const dest = (this.team === "player") ? enemyCorePos : playerCorePos;

        if (this.team === "player") {
            // Player units use A* pathfinding (smarter)
            this.path = aStarPath(g.col, g.row, dest.col, dest.row);
        } else {
            // Enemy units use BFS pathfinding (simpler)
            this.path = bfsPath(g.col, g.row, dest.col, dest.row);
        }
        this.pathIdx = 1; // skip the starting cell
    }

    /** Find nearest enemy unit in range. */
    findTarget() {
        let closest = null;
        let closestDist = Infinity;

        for (const u of units) {
            if (u.team === this.team || !u.alive) continue;
            const dx = u.x - this.x;
            const dy = u.y - this.y;
            const dist = Math.sqrt(dx * dx + dy * dy);
            if (dist < closestDist) {
                closestDist = dist;
                closest = u;
            }
        }
        // Only target if within a detection radius (larger than attack range)
        if (closest && closestDist < this.range + 40) {
            this.target = closest;
        } else {
            this.target = null;
        }
    }

    /** Update logic each frame. */
    update(dt) {
        if (!this.alive) return;

        this.wobble += dt * 5;
        if (this.flashTimer > 0) this.flashTimer -= dt;
        if (this.atkCooldown > 0) this.atkCooldown -= dt;

        // 1. Find a target enemy
        this.findTarget();

        if (this.target && this.target.alive) {
            const dx = this.target.x - this.x;
            const dy = this.target.y - this.y;
            const dist = Math.sqrt(dx * dx + dy * dy);

            if (dist <= this.range) {
                // In attack range → attack
                this.attack(this.target);
            } else {
                // Move toward target
                const nx = dx / dist;
                const ny = dy / dist;
                this.x += nx * this.speed * dt * 60;
                this.y += ny * this.speed * dt * 60;
            }
        } else {
            // 2. Follow path toward enemy core
            this.moveAlongPath(dt);
        }

        // 3. Check if reached enemy core
        const corePos = (this.team === "player") ? enemyCorePos : playerCorePos;
        const cp = gridToPixel(corePos.col, corePos.row);
        const dcx = cp.x - this.x;
        const dcy = cp.y - this.y;
        const coreDist = Math.sqrt(dcx * dcx + dcy * dcy);

        if (coreDist < cellW * 1.2) {
            // Damage enemy core
            if (this.atkCooldown <= 0) {
                if (this.team === "player") {
                    enemyCoreHp = Math.max(0, enemyCoreHp - this.atk);
                    spawnParticles(cp.x, cp.y, TEAM_COLORS.enemy.primary, 5);
                } else {
                    playerCoreHp = Math.max(0, playerCoreHp - this.atk);
                    spawnParticles(cp.x, cp.y, TEAM_COLORS.player.primary, 5);
                }
                this.atkCooldown = 1 / this.atkSpeed;
            }
        }
    }

    /** Move along the pre-computed path. */
    moveAlongPath(dt) {
        if (this.pathIdx >= this.path.length) return;

        const waypoint = this.path[this.pathIdx];
        const wp = gridToPixel(waypoint.col, waypoint.row);
        const dx = wp.x - this.x;
        const dy = wp.y - this.y;
        const dist = Math.sqrt(dx * dx + dy * dy);

        if (dist < 4) {
            // Reached waypoint, go to next
            this.pathIdx++;
        } else {
            const nx = dx / dist;
            const ny = dy / dist;
            this.x += nx * this.speed * dt * 60;
            this.y += ny * this.speed * dt * 60;
        }
    }

    /** Attack an enemy unit. */
    attack(target) {
        if (this.atkCooldown > 0) return;
        target.hp -= this.atk;
        target.flashTimer = 0.12;
        this.atkCooldown = 1 / this.atkSpeed;

        // Spawn hit particles
        spawnParticles(target.x, target.y, "#fff", 3);

        // Projectile visual for archers
        if (this.type === "archer") {
            spawnProjectile(this.x, this.y, target.x, target.y, this.team);
        }

        if (target.hp <= 0) {
            target.alive = false;
            spawnParticles(target.x, target.y, TEAM_COLORS[target.team].primary, 10);
        }
    }

    /** Draw the unit on the canvas. */
    draw() {
        if (!this.alive) return;

        const colors = TEAM_COLORS[this.team];
        const wobbleY = Math.sin(this.wobble) * 1.5;

        ctx.save();
        ctx.translate(this.x, this.y + wobbleY);

        // Glow
        ctx.shadowColor = colors.glow;
        ctx.shadowBlur  = 12;

        // Hit flash
        const fillColor = this.flashTimer > 0 ? "#ffffff" : colors.primary;

        // Draw based on unit type
        if (this.type === "swordsman") {
            // Diamond / rhombus shape
            ctx.beginPath();
            ctx.moveTo(0, -this.radius);
            ctx.lineTo(this.radius, 0);
            ctx.lineTo(0, this.radius);
            ctx.lineTo(-this.radius, 0);
            ctx.closePath();
            ctx.fillStyle = fillColor;
            ctx.fill();
            ctx.strokeStyle = colors.light;
            ctx.lineWidth = 1.5;
            ctx.stroke();
            // Sword accent line
            ctx.beginPath();
            ctx.moveTo(0, -this.radius - 4);
            ctx.lineTo(0, -this.radius + 2);
            ctx.strokeStyle = colors.light;
            ctx.lineWidth = 2;
            ctx.stroke();
        } else if (this.type === "archer") {
            // Triangle pointing forward
            const dir = this.team === "player" ? 1 : -1;
            ctx.beginPath();
            ctx.moveTo(dir * this.radius, 0);
            ctx.lineTo(-dir * this.radius * 0.6, -this.radius);
            ctx.lineTo(-dir * this.radius * 0.6, this.radius);
            ctx.closePath();
            ctx.fillStyle = fillColor;
            ctx.fill();
            ctx.strokeStyle = colors.light;
            ctx.lineWidth = 1.5;
            ctx.stroke();
        } else if (this.type === "tank") {
            // Rounded square
            const r = this.radius;
            ctx.beginPath();
            ctx.moveTo(-r, -r * 0.7);
            ctx.lineTo(r, -r * 0.7);
            ctx.lineTo(r, r * 0.7);
            ctx.lineTo(-r, r * 0.7);
            ctx.closePath();
            ctx.fillStyle = fillColor;
            ctx.fill();
            ctx.strokeStyle = colors.light;
            ctx.lineWidth = 2;
            ctx.stroke();
            // Inner armor detail
            ctx.strokeStyle = colors.dark;
            ctx.lineWidth = 1;
            ctx.strokeRect(-r * 0.5, -r * 0.35, r, r * 0.7);
        }

        ctx.shadowBlur = 0;

        // HP Bar above unit
        const barW = this.radius * 2.5;
        const barH = 3;
        const barY = -this.radius - 8;
        // Background
        ctx.fillStyle = "rgba(0,0,0,0.6)";
        ctx.fillRect(-barW / 2, barY, barW, barH);
        // HP fill
        const hpRatio = Math.max(0, this.hp / this.maxHp);
        ctx.fillStyle = hpRatio > 0.5 ? "#4ade80" : hpRatio > 0.25 ? "#fbbf24" : "#ef4444";
        ctx.fillRect(-barW / 2, barY, barW * hpRatio, barH);

        ctx.restore();
    }
}

// ─── Particles (visual effects) ─────────────
function spawnParticles(x, y, color, count) {
    for (let i = 0; i < count; i++) {
        particles.push({
            x, y,
            vx: (Math.random() - 0.5) * 80,
            vy: (Math.random() - 0.5) * 80,
            life: 0.3 + Math.random() * 0.3,
            maxLife: 0.5,
            radius: 2 + Math.random() * 3,
            color
        });
    }
}

// Projectile particles (for archer arrows)
let projectiles = [];

function spawnProjectile(sx, sy, tx, ty, team) {
    projectiles.push({
        x: sx, y: sy, tx, ty,
        speed: 300,
        color: TEAM_COLORS[team].light,
        alive: true
    });
}

function updateParticles(dt) {
    for (let i = particles.length - 1; i >= 0; i--) {
        const p = particles[i];
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        p.life -= dt;
        if (p.life <= 0) particles.splice(i, 1);
    }

    for (let i = projectiles.length - 1; i >= 0; i--) {
        const p = projectiles[i];
        const dx = p.tx - p.x;
        const dy = p.ty - p.y;
        const dist = Math.sqrt(dx * dx + dy * dy);
        if (dist < 5) { projectiles.splice(i, 1); continue; }
        p.x += (dx / dist) * p.speed * dt;
        p.y += (dy / dist) * p.speed * dt;
    }
}

function drawParticles() {
    for (const p of particles) {
        const alpha = Math.max(0, p.life / p.maxLife);
        ctx.globalAlpha = alpha;
        ctx.fillStyle = p.color;
        ctx.beginPath();
        ctx.arc(p.x, p.y, p.radius * alpha, 0, Math.PI * 2);
        ctx.fill();
    }
    ctx.globalAlpha = 1;

    for (const p of projectiles) {
        ctx.fillStyle = p.color;
        ctx.beginPath();
        ctx.arc(p.x, p.y, 3, 0, Math.PI * 2);
        ctx.fill();
    }
}

// ─── Spawning ───────────────────────────────
function spawnUnit(type, team) {
    const def = UNIT_DEFS[type];
    if (team === "player") {
        if (playerGold < def.cost) return;
        playerGold -= def.cost;
    }

    const corePos = (team === "player") ? playerCorePos : enemyCorePos;
    const cp = gridToPixel(corePos.col, corePos.row);

    // Offset spawn slightly so units don't stack
    const offsetX = (Math.random() - 0.5) * cellW;
    const offsetY = (Math.random() - 0.5) * cellH * 2;

    const unit = new Unit(type, team, cp.x + offsetX, cp.y + offsetY);
    units.push(unit);

    // Spawn effect
    spawnParticles(cp.x, cp.y, TEAM_COLORS[team].light, 6);
}

// ─── Enemy AI (Greedy Decision Making) ──────
/**
 * Greedy AI: evaluates the current situation and spawns the
 * most cost-effective counter unit.
 *
 * Strategy:
 *  - Count player units by type near the enemy side
 *  - If many swordsmen → spawn archers (range advantage)
 *  - If many archers → spawn tanks (high HP to close distance)
 *  - Default → spawn swordsmen (balanced)
 *  - Sometimes spawn random for variety
 */
let enemyGold = STARTING_GOLD;

function enemyAI(dt) {
    enemyAiTimer -= dt;
    if (enemyAiTimer > 0) return;

    // Reset timer — AI thinks every 2–4 seconds
    enemyAiTimer = 2 + Math.random() * 2;

    // Earn gold (enemy gets the same rate)
    // (gold is accumulated in the main update loop)

    // Count player unit types
    let swordsmenCount = 0;
    let archerCount    = 0;
    let tankCount      = 0;

    for (const u of units) {
        if (u.team !== "player" || !u.alive) continue;
        if (u.type === "swordsman") swordsmenCount++;
        else if (u.type === "archer") archerCount++;
        else if (u.type === "tank") tankCount++;
    }

    // Greedy decision: pick best counter
    let choice = "swordsman";

    if (swordsmenCount > archerCount + tankCount) {
        // Player has many swordsmen → archers to outrange
        choice = "archer";
    } else if (archerCount > swordsmenCount) {
        // Player has many archers → tanks to absorb damage
        choice = "tank";
    } else {
        // Balanced or player has tanks → swordsmen as default
        choice = "swordsman";
    }

    // Random variation 20% of the time
    if (Math.random() < 0.2) {
        const types = ["swordsman", "archer", "tank"];
        choice = types[Math.floor(Math.random() * types.length)];
    }

    const cost = UNIT_DEFS[choice].cost;
    if (enemyGold >= cost) {
        enemyGold -= cost;
        spawnUnit(choice, "enemy");
    }
}

// ─── Drawing ────────────────────────────────
/** Draw the grid background and obstacles. */
function drawMap() {
    // Background
    ctx.fillStyle = "#0d1117";
    ctx.fillRect(0, 0, canvas.width, canvas.height);

    // Grid lines (subtle)
    ctx.strokeStyle = "rgba(255,255,255,0.03)";
    ctx.lineWidth = 1;
    for (let c = 0; c <= GRID_COLS; c++) {
        ctx.beginPath();
        ctx.moveTo(c * cellW, 0);
        ctx.lineTo(c * cellW, canvas.height);
        ctx.stroke();
    }
    for (let r = 0; r <= GRID_ROWS; r++) {
        ctx.beginPath();
        ctx.moveTo(0, r * cellH);
        ctx.lineTo(canvas.width, r * cellH);
        ctx.stroke();
    }

    // Walls / obstacles
    for (let r = 0; r < GRID_ROWS; r++) {
        for (let c = 0; c < GRID_COLS; c++) {
            if (grid[r][c] === 1) {
                const x = c * cellW;
                const y = r * cellH;
                // Wall gradient
                const grad = ctx.createLinearGradient(x, y, x + cellW, y + cellH);
                grad.addColorStop(0, "#1e293b");
                grad.addColorStop(1, "#334155");
                ctx.fillStyle = grad;
                ctx.fillRect(x + 1, y + 1, cellW - 2, cellH - 2);
                // Border highlight
                ctx.strokeStyle = "rgba(148,163,184,0.15)";
                ctx.lineWidth = 1;
                ctx.strokeRect(x + 1, y + 1, cellW - 2, cellH - 2);
            }
        }
    }
}

/** Draw a core (base). */
function drawCore(corePos, team, hp) {
    const cp = gridToPixel(corePos.col, corePos.row);
    const colors = TEAM_COLORS[team];
    const r = cellW * 0.9;
    const hpRatio = hp / CORE_MAX_HP;

    // Pulsing glow
    const pulse = 0.7 + 0.3 * Math.sin(Date.now() / 400);

    // Outer glow ring
    ctx.beginPath();
    ctx.arc(cp.x, cp.y, r * 1.4, 0, Math.PI * 2);
    ctx.fillStyle = colors.glow;
    ctx.globalAlpha = 0.15 * pulse;
    ctx.fill();
    ctx.globalAlpha = 1;

    // Core body
    ctx.beginPath();
    ctx.arc(cp.x, cp.y, r, 0, Math.PI * 2);
    const coreGrad = ctx.createRadialGradient(cp.x, cp.y, 0, cp.x, cp.y, r);
    coreGrad.addColorStop(0, colors.light);
    coreGrad.addColorStop(0.6, colors.primary);
    coreGrad.addColorStop(1, colors.dark);
    ctx.fillStyle = coreGrad;
    ctx.shadowColor = colors.primary;
    ctx.shadowBlur = 20 * pulse;
    ctx.fill();
    ctx.shadowBlur = 0;

    // Border
    ctx.strokeStyle = colors.light;
    ctx.lineWidth = 2;
    ctx.stroke();

    // Inner emblem
    ctx.fillStyle = "rgba(255,255,255,0.25)";
    ctx.beginPath();
    ctx.arc(cp.x, cp.y, r * 0.35, 0, Math.PI * 2);
    ctx.fill();

    // HP bar below core
    const barW = r * 2.4;
    const barH = 5;
    ctx.fillStyle = "rgba(0,0,0,0.5)";
    ctx.fillRect(cp.x - barW / 2, cp.y + r + 6, barW, barH);
    ctx.fillStyle = hpRatio > 0.5 ? colors.primary : hpRatio > 0.25 ? "#fbbf24" : "#ef4444";
    ctx.fillRect(cp.x - barW / 2, cp.y + r + 6, barW * hpRatio, barH);

    // "CORE" label
    ctx.fillStyle = "rgba(255,255,255,0.6)";
    ctx.font = `bold ${Math.max(9, cellH * 0.35)}px Outfit, sans-serif`;
    ctx.textAlign = "center";
    ctx.fillText("CORE", cp.x, cp.y + r + 18);
}

// ─── HUD Update ─────────────────────────────
function updateHUD() {
    goldAmountEl.textContent = Math.floor(playerGold);

    const pRatio = playerCoreHp / CORE_MAX_HP;
    playerHpBar.style.width = (pRatio * 100) + "%";
    playerHpText.textContent = `${Math.ceil(playerCoreHp)} / ${CORE_MAX_HP}`;

    const eRatio = enemyCoreHp / CORE_MAX_HP;
    enemyHpBar.style.width = (eRatio * 100) + "%";
    enemyHpText.textContent = `${Math.ceil(enemyCoreHp)} / ${CORE_MAX_HP}`;

    // Button enable/disable based on gold
    btnSwordsman.classList.toggle("disabled", playerGold < UNIT_DEFS.swordsman.cost);
    btnArcher.classList.toggle("disabled",    playerGold < UNIT_DEFS.archer.cost);
    btnTank.classList.toggle("disabled",      playerGold < UNIT_DEFS.tank.cost);
}

// ─── Win/Lose ───────────────────────────────
function checkWinLose() {
    if (gameOver) return;

    if (enemyCoreHp <= 0) {
        gameOver = true;
        gameOverTitle.textContent = "🎉 Victory!";
        gameOverTitle.className = "win";
        gameOverMessage.textContent = "You destroyed the enemy core! Well played, Commander!";
        gameOverOverlay.classList.remove("hidden");
    } else if (playerCoreHp <= 0) {
        gameOver = true;
        gameOverTitle.textContent = "💀 Defeat";
        gameOverTitle.className = "lose";
        gameOverMessage.textContent = "Your core has been destroyed. Try again!";
        gameOverOverlay.classList.remove("hidden");
    }
}

// ─── Main Game Loop ─────────────────────────
function gameLoop(timestamp) {
    const dt = Math.min((timestamp - lastTime) / 1000, 0.05); // cap delta to avoid spiral
    lastTime = timestamp;

    if (!gameOver) {
        // Income
        goldTimer += dt;
        if (goldTimer >= 1) {
            playerGold += GOLD_PER_SEC;
            enemyGold  += GOLD_PER_SEC;
            goldTimer   -= 1;
        }

        // Update units
        for (const u of units) u.update(dt);

        // Remove dead units
        units = units.filter(u => u.alive);

        // Update particles
        updateParticles(dt);

        // Enemy AI
        enemyAI(dt);

        // Check win/lose
        checkWinLose();
    }

    // ── Render ──
    resizeCanvas(); // keep responsive
    drawMap();
    drawCore(playerCorePos, "player", playerCoreHp);
    drawCore(enemyCorePos,  "enemy",  enemyCoreHp);

    for (const u of units) u.draw();
    drawParticles();

    // HUD
    updateHUD();

    requestAnimationFrame(gameLoop);
}

// ─── Initialization ─────────────────────────
function init() {
    gameOver     = false;
    units        = [];
    particles    = [];
    projectiles  = [];
    playerGold   = STARTING_GOLD;
    enemyGold    = STARTING_GOLD;
    playerCoreHp = CORE_MAX_HP;
    enemyCoreHp  = CORE_MAX_HP;
    goldTimer    = 0;
    enemyAiTimer = 3;  // first enemy spawn after 3 seconds

    initMap();
    resizeCanvas();
    gameOverOverlay.classList.add("hidden");

    lastTime = performance.now();
    requestAnimationFrame(gameLoop);
}

// ─── Event Listeners ────────────────────────
// Spawn buttons (work with both mouse click and touch)
function handleSpawn(type) {
    if (gameOver) return;
    spawnUnit(type, "player");
}

btnSwordsman.addEventListener("click", () => handleSpawn("swordsman"));
btnArcher.addEventListener("click",    () => handleSpawn("archer"));
btnTank.addEventListener("click",      () => handleSpawn("tank"));

// Prevent double-fire on touch devices
btnSwordsman.addEventListener("touchend", (e) => { e.preventDefault(); handleSpawn("swordsman"); });
btnArcher.addEventListener("touchend",    (e) => { e.preventDefault(); handleSpawn("archer"); });
btnTank.addEventListener("touchend",      (e) => { e.preventDefault(); handleSpawn("tank"); });

// Restart button
btnRestart.addEventListener("click", init);
btnRestart.addEventListener("touchend", (e) => { e.preventDefault(); init(); });

// Prevent context menu on canvas (mobile long-press)
canvas.addEventListener("contextmenu", (e) => e.preventDefault());

// ─── Start the Game ─────────────────────────
init();
