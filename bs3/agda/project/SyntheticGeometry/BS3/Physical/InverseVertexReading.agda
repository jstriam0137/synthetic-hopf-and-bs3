{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.InverseVertexReading where

-- Cancel the exact coordinate-change route in a full inverse-chart
-- reading.  No graph path or target path is identified by truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
import SyntheticGeometry.BS3.Physical.HalfWalkReading as R
import SyntheticGeometry.BS3.Physical.InverseReadings as I

private
  variable ℓX ℓY : Level

prefix-reading : {X : Type ℓX} {x y z w : X}
  (p : x ≡ y) (q : y ≡ z) (r : z ≡ w) (s : y ≡ w)
  → q ∙ r ≡ s → (p ∙ q) ∙ r ≡ p ∙ s
prefix-reading p q r s h = sym (assoc p q r) ∙ cong (p ∙_) h

route : {X : Type ℓX} {x y z w v : X}
  (p : x ≡ y) (q : y ≡ z) (r : w ≡ z) (s : z ≡ v)
  → (p ∙ q ∙ sym r) ∙ (r ∙ s) ≡ p ∙ q ∙ s
route p q r s = sym (assoc p (q ∙ sym r) (r ∙ s))
  ∙ cong (p ∙_) (assoc (q ∙ sym r) r s ∙ cong (_∙ s) (R.rejoin q r))

route-reading : {X : Type ℓX} {x y z w v : X}
  (p : x ≡ y) (q : y ≡ z) (r : w ≡ z) (s : z ≡ v)
  (t : w ≡ v) (u : x ≡ v)
  → t ≡ r ∙ s → u ≡ p ∙ q ∙ s
  → (p ∙ q ∙ sym r) ∙ t ≡ u
route-reading p q r s t u raw target =
  cong ((p ∙ q ∙ sym r) ∙_) raw ∙ route p q r s ∙ sym target

cancel : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y z : X} {a b : Y} (u : x ≡ y) (v : y ≡ z) (t : x ≡ z)
  (h : f y ≡ a) (q : b ≡ a) → u ∙ v ≡ t
  → cong f (sym t) ∙ (cong f u ∙ h ∙ sym q)
    ≡ (cong f (sym v) ∙ h) ∙ sym q
cancel f u v t h q same = assoc (cong f (sym t)) (cong f u) (h ∙ sym q)
  ∙ cong (_∙ (h ∙ sym q)) (I.shift f u v t same)
  ∙ assoc (cong f (sym v)) h (sym q)

ray-end : {X : Type ℓX} {Y : Type ℓY} (ray : X → Y)
  {x y z : X} {a : Y} (p : a ≡ ray y) (c : x ≡ y) (n : x ≡ z)
  → (p ∙ sym (cong ray c)) ∙ cong ray n ≡ p ∙ cong ray (sym c ∙ n)
ray-end ray p c n = sym (assoc p (sym (cong ray c)) (cong ray n))
  ∙ cong (p ∙_) (sym (cong-∙ ray (sym c) n))

ray-reading : {X : Type ℓX} {Y : Type ℓY} (ray : X → Y)
  {x y z : X} {a : Y} (p : a ≡ ray x) (q : a ≡ ray y)
  (c : x ≡ y) (n : x ≡ z)
  → p ≡ q ∙ sym (cong ray c)
  → p ∙ cong ray n ≡ q ∙ cong ray (sym c ∙ n)
ray-reading ray p q c n same = cong (_∙ cong ray n) same ∙ ray-end ray q c n

natural-normal : ∀ {ℓV ℓL ℓX ℓY}
  {V : Type ℓV} {L : Type ℓL} {X : Type ℓX} {Y : Type ℓY}
  (node : V → X) (label : V → L) (read : X → Y) (ray : L → Y)
  (image : (v : V) → read (node v) ≡ ray (label v)) (setL : isSet L)
  {v w : V} {l : L} (p : v ≡ w) (n : label v ≡ l) (s : label w ≡ l)
  → cong read (sym (cong node p)) ∙ (image v ∙ cong ray n)
    ≡ image w ∙ cong ray s
natural-normal node label read ray image setL {v} {w} {l} p n s =
  Square→compPath (λ i j → calibrated (~ i) j)
  ∙ sym (rUnit (image w ∙ cong ray s))
  where
  labels : PathP (λ i → label (p i) ≡ l) n s
  labels = isProp→PathP (λ i → setL (label (p i)) l) n s
  calibrated : (i : I) → read (node (p i)) ≡ ray l
  calibrated i = image (p i) ∙ cong ray (labels i)
