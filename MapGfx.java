package jm;

import com.mojang.blaze3d.platform.NativeImage;
import java.awt.image.BufferedImage;
import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.Map;
import java.util.concurrent.ConcurrentLinkedQueue;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import javax.imageio.ImageIO;
import net.minecraft.client.Minecraft;
import net.minecraft.client.gui.GuiGraphicsExtractor;
import net.minecraft.client.renderer.RenderPipelines;
import net.minecraft.client.renderer.texture.DynamicTexture;
import net.minecraft.resources.Identifier;

/**
 * Движок карты как в JourneyMap: мир режется на регионы 128x128 блоков, каждый регион — готовая картинка (текстура).
 * Рисуем только видимые регионы: сдвиг и зум мгновенные, обновляются только изменившиеся регионы (в фоне).
 * 1 пиксель картинки = 1 блок, на экране рисуется в реальных пикселях (без крупных квадратов).
 */
public final class MapGfx {
    private MapGfx() {}

    static final int R = 128;

    static final class Reg {
        Identifier id;
        volatile boolean building, dead;
        boolean dirty = true;
        long lastBuild, lastUse;
    }

    static final Map<String, Map<Long, Reg>> layers = new HashMap<>();
    static Map<Long, Reg> regs = new HashMap<>();
    static String regKey = "";
    static int builtType = -1, frames, counter;
    static final ConcurrentLinkedQueue<Object[]> ready = new ConcurrentLinkedQueue<>();
    static final ExecutorService POOL = Executors.newFixedThreadPool(2, r -> {
        Thread t = new Thread(r, "atlasnova-map");
        t.setDaemon(true);
        return t;
    });

    // ================= 3D-вид (рельеф с деревьями и домами, настоящие цвета блоков) =================
    static final int W3 = 640, H3 = 360;
    static Identifier id3;
    static volatile boolean busy3;
    static String sig3 = "";
    static final ConcurrentLinkedQueue<byte[]> ready3 = new ConcurrentLinkedQueue<>();
    static double c3x, c3z, c3h, c3yaw, c3hor, c3sc;
    static int c3far;

    static void cam3(double cx, double cz, double zoomH, double yaw, double tilt) {
        int gh = new Data.Sampler().h((int) Math.floor(cx), (int) Math.floor(cz));
        double ground = gh == Fx.MIN ? 64 : gh;
        c3yaw = yaw;
        c3hor = H3 * (0.42 - 0.5 * tilt);
        c3sc = H3 * 0.95;
        double dh = zoomH + 60 * tilt;
        double target = Math.max(30, 0.55 * H3 - c3hor);
        double back = dh * c3sc / target;
        double fx = -Math.sin(yaw), fz = -Math.cos(yaw);
        c3x = cx - fx * back;
        c3z = cz - fz * back;
        c3h = ground + dh;
        c3far = (int) Math.min(900, back + 260);
    }

    /** Позиция блока на экране в 3D-виде (в координатах GUI). */
    public static int[] proj3(double bx, double by, double bz, int gx, int gy, int gw, int gh) {
        double fx = -Math.sin(c3yaw), fz = -Math.cos(c3yaw), rx = Math.cos(c3yaw), rz = -Math.sin(c3yaw);
        double dx = bx - c3x, dz = bz - c3z;
        double zf = dx * fx + dz * fz;
        if (zf < 2) return new int[] {-9999, -9999};
        double xr = dx * rx + dz * rz;
        double sx = W3 / 2.0 + xr / zf * (W3 / 2.0), sy = (c3h - by) / zf * c3sc + c3hor;
        return new int[] {(int) (gx + sx / W3 * gw), (int) (gy + sy / H3 * gh)};
    }

    static void render3(double camx, double camz, double camh, double yaw, double hor, double sc, int zfar, int type, Map<Long, Data.Tile> m) {
        try {
            int W = W3, H = H3;
            int[] out = new int[W * H];
            int top = 0x6FA8DC, bot = 0xC4E1F6;
            for (int y = 0; y < H; y++) {
                float t = Math.min(1f, Math.max(0f, (float) (y / Math.max(1.0, hor + 40))));
                int r = (int) (((top >> 16) & 255) * (1 - t) + ((bot >> 16) & 255) * t), g2 = (int) (((top >> 8) & 255) * (1 - t) + ((bot >> 8) & 255) * t), b = (int) ((top & 255) * (1 - t) + (bot & 255) * t);
                java.util.Arrays.fill(out, y * W, y * W + W, 0xFF000000 | (r << 16) | (g2 << 8) | b);
            }
            int[] yb = new int[W];
            java.util.Arrays.fill(yb, H);
            Data.Sampler s = new Data.Sampler(m);
            double sn = Math.sin(yaw), cs = Math.cos(yaw), dz = 1;
            for (double z = 1; z < zfar; z += dz) {
                double plx = -cs * z - sn * z, ply = sn * z - cs * z, prx = cs * z - sn * z, pry = -sn * z - cs * z;
                double dx = (prx - plx) / W, dy = (pry - ply) / W;
                double px = plx + camx, py = ply + camz;
                double fog = Math.min(1.0, z / zfar);
                fog = fog * fog * 0.75;
                for (int i = 0; i < W; i++, px += dx, py += dy) {
                    int tx = (int) Math.floor(px), tz = (int) Math.floor(py);
                    int c = s.col(tx, tz);
                    if (c == 0) continue;
                    int hh = s.h(tx, tz);
                    int ytop = (int) ((camh - hh) / z * sc + hor);
                    if (ytop < 0) ytop = 0;
                    if (ytop >= yb[i]) continue;
                    int col = Fx.texel3(s, tx, tz, type);
                    int r = (int) (((col >> 16) & 255) * (1 - fog) + 0xC4 * fog), g2 = (int) (((col >> 8) & 255) * (1 - fog) + 0xE1 * fog), b = (int) ((col & 255) * (1 - fog) + 0xF6 * fog);
                    int fc = 0xFF000000 | (r << 16) | (g2 << 8) | b;
                    for (int y = ytop; y < yb[i]; y++) out[y * W + i] = fc;
                    yb[i] = ytop;
                }
                dz += 0.012;
            }
            BufferedImage im = new BufferedImage(W, H, BufferedImage.TYPE_INT_ARGB);
            im.setRGB(0, 0, W, H, out, 0, W);
            ByteArrayOutputStream bo = new ByteArrayOutputStream();
            ImageIO.write(im, "png", bo);
            ready3.add(bo.toByteArray());
        } catch (Throwable e) {
            busy3 = false;
        }
    }

    /** 3D-вид карты: перетаскивай мышью с зажатыми ЛКМ+ПКМ, колесо — высота камеры. */
    public static void draw3D(GuiGraphicsExtractor g, double cx, double cz, double zoomH, double yaw, double tilt, int gx, int gy, int gw, int gh) {
        Minecraft mc = Minecraft.getInstance();
        select(Data.curKey, Cfg.type);
        pump(mc);
        cam3(cx, cz, zoomH, yaw, tilt);
        String sig = (int) Math.floor(cx) + "," + (int) Math.floor(cz) + "," + Math.round(yaw * 60) + "," + Math.round(tilt * 60) + "," + (int) zoomH + "," + Cfg.type + "," + Data.curKey + "," + (Data.scanVer >> 3);
        if (!busy3 && !sig.equals(sig3)) {
            busy3 = true;
            sig3 = sig;
            final double a = c3x, b = c3z, c = c3h, d = c3yaw, e = c3hor, f = c3sc;
            final int far = c3far, type = Cfg.type;
            final Map<Long, Data.Tile> m = Data.cur;
            POOL.execute(() -> render3(a, b, c, d, e, f, far, type, m));
        }
        g.fill(gx, gy, gx + gw, gy + gh, 0xFF9CC4E8);
        if (id3 != null) g.blit(RenderPipelines.GUI_TEXTURED, id3, gx, gy, 0f, 0f, gw, gh, W3, H3, W3, H3);
    }

    static void trash(Reg r) {
        r.dead = true;
        if (r.id != null) Fx.trash.add(new Object[] {r.id, System.currentTimeMillis()});
        r.id = null;
    }

    static void resetAll() {
        for (Map<Long, Reg> m : layers.values()) for (Reg r : m.values()) trash(r);
        layers.clear();
        regs = layers.computeIfAbsent(regKey, k -> new HashMap<>());
    }

    /** Новый мир / выход из мира. */
    public static void reset() {
        resetAll();
    }

    static void select(String key, int type) {
        if (type != builtType) {
            builtType = type;
            resetAll();
        }
        if (!key.equals(regKey)) {
            regKey = key;
            regs = layers.computeIfAbsent(key, k -> new HashMap<>());
        }
    }

    /** Чанк пересканирован — регион нужно перерисовать. */
    public static void markDirty(int cx, int cz) {
        select(Data.curKey, Cfg.type);
        Reg r = regs.get(Data.key(Math.floorDiv(cx, 8), Math.floorDiv(cz, 8)));
        if (r != null) r.dirty = true;
    }

    static void queue(Reg r, int rx, int rz, long now) {
        r.building = true;
        r.dirty = false;
        r.lastBuild = now;
        final Map<Long, Data.Tile> m = Data.cur;
        final int type = Cfg.type;
        final boolean cave = Data.curKey.contains("#c");
        POOL.execute(() -> {
            try {
                int[] px = new int[R * R];
                Data.Sampler s = new Data.Sampler(m);
                boolean any = false;
                for (int j = 0; j < R; j++) {
                    for (int i = 0; i < R; i++) {
                        int c = Fx.texel(s, rx * R + i, rz * R + j, type);
                        if (c != 0) {
                            any = true;
                            if (cave) {
                                int rr = Math.min(255, (int) (((c >> 16) & 255) * 0.85f)), gg = Math.min(255, (int) (((c >> 8) & 255) * 0.92f)), bb = Math.min(255, (int) ((c & 255) * 1.08f));
                                c = (c & 0xFF000000) | (rr << 16) | (gg << 8) | bb;
                            }
                        }
                        px[j * R + i] = c;
                    }
                }
                if (!any) {
                    ready.add(new Object[] {r, null});
                    return;
                }
                BufferedImage im = new BufferedImage(R, R, BufferedImage.TYPE_INT_ARGB);
                im.setRGB(0, 0, R, R, px, 0, R);
                ByteArrayOutputStream bo = new ByteArrayOutputStream();
                ImageIO.write(im, "png", bo);
                ready.add(new Object[] {r, bo.toByteArray()});
            } catch (Throwable e) {
                r.building = false;
            }
        });
    }

    static void pump(Minecraft mc) {
        byte[] p3 = ready3.poll();
        if (p3 != null) {
            try {
                NativeImage ni = NativeImage.read(new ByteArrayInputStream(p3));
                DynamicTexture t = new DynamicTexture(() -> "atlasnova 3d", ni);
                Identifier nid = Identifier.fromNamespaceAndPath("jmlite", "v3/" + (counter++));
                mc.getTextureManager().register(nid, t);
                if (id3 != null) Fx.trash.add(new Object[] {id3, System.currentTimeMillis()});
                id3 = nid;
            } catch (Throwable e) {
                // пропускаем
            }
            busy3 = false;
        }
        for (int n = 0; n < 3; n++) {
            Object[] o = ready.poll();
            if (o == null) break;
            Reg r = (Reg) o[0];
            byte[] png = (byte[]) o[1];
            r.building = false;
            if (r.dead || png == null) continue;
            try {
                NativeImage ni = NativeImage.read(new ByteArrayInputStream(png));
                DynamicTexture t = new DynamicTexture(() -> "atlasnova region", ni);
                Identifier nid = Identifier.fromNamespaceAndPath("jmlite", "reg/" + (counter++));
                mc.getTextureManager().register(nid, t);
                if (r.id != null) Fx.trash.add(new Object[] {r.id, System.currentTimeMillis()});
                r.id = nid;
            } catch (Throwable e) {
                // пропускаем
            }
        }
        if (++frames % 240 == 0) {
            long now = System.currentTimeMillis();
            for (Map<Long, Reg> m : layers.values()) {
                m.values().removeIf(r -> {
                    if (now - r.lastUse > 20000 && !r.building) {
                        trash(r);
                        return true;
                    }
                    return false;
                });
            }
        }
    }

    /**
     * Рисует карту в прямоугольник GUI (gx, gy, gw, gh). Центр вида — блок (cx, cz), ppb — реальных пикселей на блок.
     * shape: 0 — прямоугольник, 1 — круг.
     */
    public static void draw(GuiGraphicsExtractor g, double cx, double cz, double ppb, int gx, int gy, int gw, int gh, int shape, int bg) {
        Minecraft mc = Minecraft.getInstance();
        double gs = mc.getWindow().getGuiScale();
        select(Data.curKey, Cfg.type);
        pump(mc);
        ArrayList<int[]> bands = new ArrayList<>();
        if (shape == 1) {
            for (int j = 0; j < gh; j += 2) {
                double dy = (j + 1.0 - gh / 2.0) / (gh / 2.0);
                double half = Math.sqrt(Math.max(0, 1 - dy * dy)) * gw / 2.0;
                int x0 = (int) Math.round(gx + gw / 2.0 - half), x1 = (int) Math.round(gx + gw / 2.0 + half);
                if (x1 > x0) bands.add(new int[] {x0, gy + j, x1, gy + Math.min(gh, j + 2)});
            }
        } else {
            bands.add(new int[] {gx, gy, gx + gw, gy + gh});
        }
        for (int[] b : bands) g.fill(b[0], b[1], b[2], b[3], bg);
        double cxr = (gx + gw / 2.0) * gs, cyr = (gy + gh / 2.0) * gs;
        double hx = gw * gs / ppb / 2 + 2, hz = gh * gs / ppb / 2 + 2;
        int rx0 = Math.floorDiv((int) Math.floor(cx - hx), R), rx1 = Math.floorDiv((int) Math.floor(cx + hx), R);
        int rz0 = Math.floorDiv((int) Math.floor(cz - hz), R), rz1 = Math.floorDiv((int) Math.floor(cz + hz), R);
        long now = System.currentTimeMillis();
        ArrayList<Object[]> vis = new ArrayList<>();
        for (int rz = rz0; rz <= rz1; rz++) {
            for (int rx = rx0; rx <= rx1; rx++) {
                long key = Data.key(rx, rz);
                Reg r = regs.get(key);
                if (r == null) {
                    r = new Reg();
                    regs.put(key, r);
                }
                r.lastUse = now;
                if (r.dirty && !r.building && now - r.lastBuild > 350) queue(r, rx, rz, now);
                if (r.id == null) continue;
                int x0 = (int) Math.floor(cxr + (rx * (double) R - cx) * ppb), x1 = (int) Math.floor(cxr + ((rx + 1) * (double) R - cx) * ppb);
                int y0 = (int) Math.floor(cyr + (rz * (double) R - cz) * ppb), y1 = (int) Math.floor(cyr + ((rz + 1) * (double) R - cz) * ppb);
                vis.add(new Object[] {r.id, x0, y0, x1 - x0, y1 - y0});
            }
        }
        float inv = (float) (1.0 / gs);
        for (int[] b : bands) {
            g.enableScissor(b[0], b[1], b[2], b[3]);
            g.pose().pushMatrix();
            g.pose().scale(inv, inv);
            for (Object[] v : vis) {
                g.blit(RenderPipelines.GUI_TEXTURED, (Identifier) v[0], (Integer) v[1], (Integer) v[2], 0f, 0f, (Integer) v[3], (Integer) v[4], R, R, R, R);
            }
            g.pose().popMatrix();
            g.disableScissor();
        }
        if (shape == 1) {
            for (int[] b : bands) {
                g.fill(b[0] - 2, b[1], b[0], b[3], 0xFF000000);
                g.fill(b[2], b[1], b[2] + 2, b[3], 0xFF000000);
            }
            if (!bands.isEmpty()) {
                int[] f = bands.get(0), l = bands.get(bands.size() - 1);
                g.fill(f[0], f[1] - 2, f[2], f[1], 0xFF000000);
                g.fill(l[0], l[3], l[2], l[3] + 2, 0xFF000000);
            }
        } else {
            Fx.frame(g, gx - 1, gy - 1, gw + 2, gh + 2, 0xFF000000);
            Fx.frame(g, gx - 2, gy - 2, gw + 4, gh + 4, 0xFF000000);
        }
    }
}
