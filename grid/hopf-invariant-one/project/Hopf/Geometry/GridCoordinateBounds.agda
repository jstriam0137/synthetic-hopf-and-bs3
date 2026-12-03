{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridCoordinateBounds where

-- Uniform centered coordinates on any bounded mesh of radius R.
-- Every edge has integral length one; no concrete vertex list is used.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Nat as N
import Cubical.Data.Nat.Order as O
import Cubical.Data.FinData as F
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
import Cubical.Data.Int as Z
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes using (Side; low; high; endpoint; Facet)
open import Hopf.Geometry.GridBoundary using (Boundary)
open import Hopf.Geometry.GridSigns using (integer-vertex)
open import Hopf.Geometry.GridEnergy using (square; energy; coordinate-energy-bound; energy-upper-bound)

centered : ℕ → ℕ → ℤ
centered radius k = pos k Z.- pos radius

line-value : {N : ℕ} (offset : ℕ) → LineCell N → Bool → ℤ
line-value offset p b = centered offset (F.toℕ (line-vertex p b))

private
  natural-difference-bound : (m n bound : ℕ) →
    m O.≤ n N.+ bound → n O.≤ m N.+ bound → abs (m Z.ℕ- n) O.≤ bound
  natural-difference-bound zero zero bound h k = O.zero-≤
  natural-difference-bound zero (suc n) bound h k = k
  natural-difference-bound (suc m) zero bound h k = h
  natural-difference-bound (suc m) (suc n) bound h k =
    natural-difference-bound m n bound (O.pred-≤-pred h) (O.pred-≤-pred k)

centered-bound : (radius k : ℕ) → k O.≤ radius N.+ radius → abs (centered radius k) O.≤ radius
centered-bound radius k h = subst (O._≤ radius) (cong abs (Z.pos- k radius))
  (natural-difference-bound k radius radius h O.≤SumRight)

vertex-coordinate-bound : {n : ℕ} (radius : ℕ)
  (p : Cell (radius N.+ radius) n) (b : VertexChoice n) (i : F.Fin n) →
  abs (integer-vertex radius p b i) O.≤ radius
vertex-coordinate-bound radius p b i =
  centered-bound radius (F.toℕ (vertex-vector p b i))
    (O.pred-≤-pred (F.toℕ<n (vertex-vector p b i)))

vertex-energy-upper : {n : ℕ} (radius : ℕ)
  (p : Cell (radius N.+ radius) n) (b : VertexChoice n) →
  energy (integer-vertex radius p b) O.≤ n N.· square radius
vertex-energy-upper radius p b = energy-upper-bound _ radius (vertex-coordinate-bound radius p b)

endpoint-value : (radius : ℕ) (s : Side) → ℤ
endpoint-value radius low = Z.- pos radius
endpoint-value radius high = pos radius

centered-endpoint : (radius : ℕ) (s : Side) →
  centered radius (F.toℕ (endpoint (radius N.+ radius) s)) ≡ endpoint-value radius s
centered-endpoint radius low = sym (Z.pos0+ (Z.- pos radius))
centered-endpoint radius high =
  cong (centered radius) (F.toFromId (radius N.+ radius)) ∙
  cong (Z._- pos radius) (Z.pos+ radius radius) ∙ Z.plusMinus (pos radius) (pos radius)

endpoint-magnitude : (radius : ℕ) (s : Side) → abs (endpoint-value radius s) ≡ radius
endpoint-magnitude radius low = Z.abs- (pos radius)
endpoint-magnitude radius high = refl

facet-coordinate-value : {n : ℕ} (radius : ℕ) (i : F.Fin n) (s : Side)
  (p : Cell (radius N.+ radius) n) → Facet i s p → (b : VertexChoice n) →
  integer-vertex radius p b i ≡ endpoint-value radius s
facet-coordinate-value radius i s p h b =
  cong (λ c → line-value radius c (b i)) h ∙ centered-endpoint radius s

facet-energy-lower : {n : ℕ} (radius : ℕ) (i : F.Fin n) (s : Side)
  (p : Cell (radius N.+ radius) n) → Facet i s p → (b : VertexChoice n) →
  square radius O.≤ energy (integer-vertex radius p b)
facet-energy-lower radius i s p h b =
  subst (λ r → square r O.≤ energy (integer-vertex radius p b))
    (cong abs (facet-coordinate-value radius i s p h b) ∙ endpoint-magnitude radius s)
    (coordinate-energy-bound (integer-vertex radius p b) i)

boundary-energy-lower : {n : ℕ} (radius : ℕ)
  (p : Cell (radius N.+ radius) n) → Boundary p → (b : VertexChoice n) →
  square radius O.≤ energy (integer-vertex radius p b)
boundary-energy-lower radius p h b =
  PT.rec O.isProp≤ (λ { (i , s , f) → facet-energy-lower radius i s p f b }) h

private
  centered-step : (radius k : ℕ) → centered radius (suc k) Z.- centered radius k ≡ pos 1
  centered-step radius k =
    cong (Z._- centered radius k) (sym (Z.sucℤ+ (pos k) (Z.- pos radius))) ∙
    sym (Z.sucℤ+ (centered radius k) (Z.- centered radius k)) ∙
    cong Z.sucℤ (Z.-Cancel (centered radius k))

  same-difference : (z : ℤ) → abs (z Z.- z) O.≤ 1
  same-difference z = subst (O._≤ 1) (sym (cong abs (Z.-Cancel z))) O.zero-≤

edge-step : {N : ℕ} (offset : ℕ) (i : F.Fin N) →
  line-value offset (edge i) true Z.- line-value offset (edge i) false ≡ pos 1
edge-step offset i =
  cong (Z._-_ (line-value offset (edge i) true))
    (cong (centered offset) (F.weakenRespToℕ i)) ∙ centered-step offset (F.toℕ i)

line-diameter : {N : ℕ} (offset : ℕ) (p : LineCell N) (b c : Bool) →
  abs (line-value offset p b Z.- line-value offset p c) O.≤ 1
line-diameter offset (vertex i) b c = same-difference (centered offset (F.toℕ i))
line-diameter offset (edge i) false false = same-difference (line-value offset (edge i) false)
line-diameter offset (edge i) true true = same-difference (line-value offset (edge i) true)
line-diameter offset (edge i) true false =
  subst (O._≤ 1) (sym (cong abs (edge-step offset i))) O.≤-refl
line-diameter offset (edge i) false true =
  subst (O._≤ 1)
    (sym (cong abs (Z.-AntiComm (line-value offset (edge i) false) (line-value offset (edge i) true)) ∙
      Z.abs- (line-value offset (edge i) true Z.- line-value offset (edge i) false) ∙
      cong abs (edge-step offset i))) O.≤-refl

vertex-coordinate-diameter : {N n : ℕ} (offset : ℕ) (p : Cell N n)
  (b c : VertexChoice n) (i : F.Fin n) →
  abs (integer-vertex offset p b i Z.- integer-vertex offset p c i) O.≤ 1
vertex-coordinate-diameter offset p b c i = line-diameter offset (coordinate p i) (b i) (c i)

vertex-energy-diameter : {N n : ℕ} (offset : ℕ) (p : Cell N n)
  (b c : VertexChoice n) →
  energy (λ i → integer-vertex offset p b i Z.- integer-vertex offset p c i) O.≤ n N.· 1
vertex-energy-diameter offset p b c =
  energy-upper-bound _ 1 (vertex-coordinate-diameter offset p b c)
