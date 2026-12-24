let slide (total : float) (next : float) (oldest : float) : {t : float | t >= 0.} =
  total +. next -. oldest
