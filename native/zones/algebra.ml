(* Equations between products of whole numbers, for outline_laws.ml. *)
open Bigint

let (cancel @ total) (a : t) (b : t) (c : t) (x : t) (y : t) (z : t) : {u : unit | c * (a * y - b * x) + a * (b * z - c * y) + b * (c * x - a * z) = 0Z} =
  ghost_ (let _ : {u : unit | c * (a * y - b * x) = a * c * y - b * c * x} = () in let _ : {u : unit | a * (b * z - c * y) = a * b * z - a * c * y} = () in let _ : {u : unit | b * (c * x - a * z) = b * c * x - a * b * z} = () in ())

let (swapped_cancel @ total) (x : t) (y : t) (z : t) (a : t) (b : t) (c : t) : {u : unit | z * (a * y - b * x) + x * (b * z - c * y) + y * (c * x - a * z) = 0Z} =
  ghost_ (cancel a b c x y z; let _ : {u : unit | z * (a * y - b * x) = a * (y * z) - b * (x * z)} = () in let _ : {u : unit | x * (b * z - c * y) = b * (x * z) - c * (x * y)} = () in
    let _ : {u : unit | y * (c * x - a * z) = c * (x * y) - a * (y * z)} = () in ())

let (twice_area @ total) (a : t) (b : t) (c : t) (x : t) (y : t) (z : t) : {u : unit | (a * y - b * x) + (b * z - c * y) + (c * x - a * z) = (b - a) * (z - x) - (c - a) * (y - x)} =
  ghost_ (let _ : {u : unit | (b - a) * (z - x) = b * z - b * x - a * z + a * x} = () in let _ : {u : unit | (c - a) * (y - x) = c * y - c * x - a * y + a * x} = () in ())

let (three @ total) (p : t) (q : t) (r : t) (a : t) (b : t) (c : {c : t | r * a + p * b + q * c = 0Z}) : {u : unit | (p + q) * a + ((q + r) * b + (r + p) * c) = (p + q + r) * (a + b + c)} =
  ghost_ (let _ : {u : unit | (p + q) * a = (p + q + r) * a - r * a} = () in let _ : {u : unit | (q + r) * b = (p + q + r) * b - p * b} = () in let _ : {u : unit | (r + p) * c = (p + q + r) * c - q * c} = () in
    let k = p + q + r in let _ : {u : unit | k * (a + b + c) = k * a + k * b + k * c} = () in ())

let (four_terms @ total) (w : t) (e : t) (d : t) (n : t) :
    {u : unit | (w * d - e * d) + ((e * n - e * d) + ((e * n - w * n) + (w * d - w * n))) = 2Z * ((e - w) * (n - d))
      && (w + e) * (w * d - e * d) + ((e + e) * (e * n - e * d) + ((e + w) * (e * n - w * n) + (w + w) * (w * d - w * n))) = 3Z * ((w + e) * ((e - w) * (n - d)))} =
  ghost_ (let h = n - d in let k = e - w in let _ : {u : unit | w * d - e * d = ~-(d * k)} = () in let _ : {u : unit | e * n - e * d = e * h} = () in let _ : {u : unit | e * n - w * n = n * k} = () in
    let _ : {u : unit | w * d - w * n = ~-(w * h)} = () in let _ : {u : unit | n * k - d * k = k * h} = () in let _ : {u : unit | e * h - w * h = k * h} = () in
    let c = w + e in let _ : {u : unit | c * (n * k) - c * (d * k) = c * (k * h)} = () in let _ : {u : unit | e * (e * h) - w * (w * h) = c * (k * h)} = () in ())

let (four_terms_y @ total) (w : t) (e : t) (d : t) (n : t) :
    {u : unit | (d + d) * (w * d - e * d) + ((d + n) * (e * n - e * d) + ((n + n) * (e * n - w * n) + (n + d) * (w * d - w * n))) = 3Z * ((d + n) * ((e - w) * (n - d)))} =
  ghost_ (let h = n - d in let k = e - w in let _ : {u : unit | w * d - e * d = ~-(d * k)} = () in let _ : {u : unit | e * n - e * d = e * h} = () in let _ : {u : unit | e * n - w * n = n * k} = () in
    let _ : {u : unit | w * d - w * n = ~-(w * h)} = () in
    let c = d + n in let _ : {u : unit | c * (e * h) - c * (w * h) = c * (k * h)} = () in let _ : {u : unit | n * (n * k) - d * (d * k) = c * (k * h)} = () in ())

let (turn_x @ total) (a : t) (b : t) (x : t) (y : t) (dx : t) (dy : t) :
    {u : unit | (a + b) * (dx * (y - x) - dy * (b - a)) = dx * (a * y - b * x) + dx * (b * y - a * x) - dy * (b * b - a * a)} =
  ghost_ (let _ : {u : unit | (a + b) * (dx * (y - x)) = dx * ((a + b) * (y - x))} = () in let _ : {u : unit | (a + b) * (dy * (b - a)) = dy * ((a + b) * (b - a))} = () in
    let _ : {u : unit | (a + b) * (y - x) = (a * y - b * x) + (b * y - a * x)} = () in let _ : {u : unit | (a + b) * (b - a) = b * b - a * a} = () in ())

let (spread @ total) (c : t) (d : t) (t : t) (turn : t) (k : {k : t | c * turn = d * t + k}) : {u : unit | (c + 2Z * d) * (t + turn) = c * t + 3Z * d * t + k + 2Z * d * turn} =
  ghost_ (let _ : {u : unit | (c + 2Z * d) * (t + turn) = c * t + c * turn + 2Z * (d * t) + 2Z * (d * turn)} = () in ())

let (term_moved @ total) (a : t) (b : t) (x : t) (y : t) (dx : t) (dy : t) (t : {t : t | t = a * y - b * x}) (turn : {k : t | k = dx * (y - x) - dy * (b - a)}) :
    {u : unit | (a + dx + (b + dx)) * (t + turn) = (a + b) * t + 3Z * dx * t + dx * (b * y - a * x) - dy * (b * b - a * a) + 2Z * dx * turn} =
  ghost_ (turn_x a b x y dx dy; let k = dx * (b * y - a * x) - dy * (b * b - a * a) in spread (a + b) dx t turn k;
    let c = a + dx + (b + dx) in let _ : {u : unit | c = a + b + 2Z * dx} = () in ())

let (area_moved @ total) (a : t) (b : t) (x : t) (y : t) (dx : t) (dy : t) : {u : unit | (a + dx) * (y + dy) - (b + dx) * (x + dy) = (a * y - b * x) + (dx * (y - x) - dy * (b - a))} =
  ghost_ (let _ : {u : unit | (a + dx) * (y + dy) = a * y + a * dy + dx * y + dx * dy} = () in let _ : {u : unit | (b + dx) * (x + dy) = b * x + b * dy + dx * x + dx * dy} = () in ())

let (moved_x @ total) (a : t) (b : t) (x : t) (y : t) (dx : t) (dy : t) (m : {m : t | m = (a + dx) * (y + dy) - (b + dx) * (x + dy)}) (t : {t : t | t = a * y - b * x}) (turn : {k : t | k = dx * (y - x) - dy * (b - a)}) :
    {u : unit | m = t + turn && (a + dx + (b + dx)) * m = (a + b) * t + 3Z * dx * t + dx * (b * y - a * x) - dy * (b * b - a * a) + 2Z * dx * turn} =
  ghost_ (area_moved a b x y dx dy; term_moved a b x y dx dy t turn)

let (moved_y @ total) (a : t) (b : t) (x : t) (y : t) (dx : t) (dy : t) (m : {m : t | m = (a + dx) * (y + dy) - (b + dx) * (x + dy)}) (t : {t : t | t = a * y - b * x}) (turn : {k : t | k = dx * (y - x) - dy * (b - a)}) :
    {u : unit | (x + dy + (y + dy)) * m = (x + y) * t + 3Z * dy * t + dx * (y * y - x * x) - dy * (b * y - a * x) + 2Z * dy * turn} =
  ghost_ (area_moved a b x y dx dy; let back = ~-turn in let over = ~-t in term_moved x y a b dy dx over back;
    let c = x + dy + (y + dy) in let _ : {u : unit | c * (over + back) = ~-(c * m)} = () in ())
