{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialConnecting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Sum.Base using () renaming (inl to real; inr to extra)
import Cubical.Data.FinData.Base as F
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1; EM→ΩEM+1-0ₖ; EM≃ΩEM+1∙; EM≃ΩEM+1; isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (into; pair; boundary)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (Disk; plus)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops; universal; track; on-sphere)
import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation as O
open import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary using (disk-arrow)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCounit as C

-- Move the last facet's connecting loop onto the radial direction of the
-- whole disk. The third-dimensional square covers the side seam.
module Local (s : ℕ) (Y : Pointed₀) (h : typ (Loops s (Ω Y))) where
  private
    D = Disk (suc s)
    B = boundary (pair (suc s))
    f = into (pair (suc s))
    u = universal s (Ω Y) h
    α = track s (Ω Y) h
  boundary-loop : B → typ (Ω Y)
  boundary-loop b = on-sphere s (Ω Y) h .fst (O.One.last s .fst b)
  start : C.ConeData f Y
  start = (λ _ → pt Y) , boundary-loop
  end : C.ConeData f Y
  end = universal (suc s) Y h , track (suc s) Y h

  private
    corner : (b : boundary (pair s)) → I → I → I → I → typ Y
    corner b t v i j = hcomp
      (λ k → λ { (v = i1) → pt Y
               ; (t = i0) → α b i1 (v ∨ (j ∧ ~ i))
               ; (i = i0) → α b (~ t) (v ∨ j)
               ; (i = i1) → α b ((~ t) ∨ j) v
               ; (j = i0) → α b (~ t) v
               ; (j = i1) → α b ((~ t) ∨ (i ∨ k)) (v ∨ ~ i) })
      (α b ((~ t) ∨ (i ∧ j)) (v ∨ (j ∧ ~ i)))
  move : start ≡ end
  move i .fst (inl d) = u d (~ i)
  move i .fst (inr tt) = pt Y
  move i .fst (push d v) = u d (v ∨ ~ i)
  move i .snd (inl d) j = u d (j ∧ ~ i)
  move i .snd (inr (inl b)) j = corner b i1 i0 i j
  move i .snd (inr (inr tt)) j = pt Y
  move i .snd (inr (push b t)) j = corner b i1 t i j
  move i .snd (push b t) j = corner b t i0 i j

module At (U : Type₀) (s t : ℕ) (G : AbGroup ℓ-zero) (h : U → typ (Loops s (EM∙ G (s + t)))) where
  private
    d = s + t
    Y = EM∙ G (suc d)
    Z = EM∙ G d
    B = boundary (pair (suc s))
    D = Disk (suc s)
    f = into (pair (suc s))
    q = EM≃ΩEM+1∙ {G = G} d
    shifted-line : (u : U) → PathP (λ i → typ (Loops s (q i))) (h u) _
    shifted-line u = transport-filler (λ i → typ (Loops s (q i))) (h u)
  shifted : U → typ (Loops (suc s) Y)
  shifted u = shifted-line u i1
  arrow : plus (U × B) →∙ plus (U × D)
  arrow = disk-arrow U s
  module L = LES.Sequence arrow G d
  entry : plus (U × B) →∙ Z
  entry .fst (real (u , b)) = on-sphere s Z (h u) .fst (O.One.last s .fst b)
  entry .fst (extra tt) = pt Z
  entry .snd = refl
  -- The extra basepoint contributes a separate constant disk and cone.
  representative : cofib∙ (arrow .fst) →∙ Y
  representative .fst (inl tt) = pt Y
  representative .fst (inr (real (u , z))) = universal (suc s) Y (shifted u) z
  representative .fst (inr (extra tt)) = pt Y
  representative .fst (push (real (u , b)) k) = track (suc s) Y (shifted u) b k
  representative .fst (push (extra tt) k) = pt Y
  representative .snd = refl

  private
    first : (u : U) (b : B) → EM→ΩEM+1 d (entry .fst (real (u , b))) ≡ Local.boundary-loop s Y (shifted u) b
    first u b = sym (uaβ (EM≃ΩEM+1 d) (entry .fst (real (u , b)))) ∙
      fromPathP (λ i → on-sphere s (q i) (shifted-line u i) .fst (O.One.last s .fst b))
    step : (i : I) → C.ConeData (arrow .fst) Y
    step i .fst (real (u , z)) = Local.move s Y (shifted u) i .fst z
    step i .fst (extra tt) = pt Y
    step i .snd (real (u , b)) = Local.move s Y (shifted u) i .snd b
    step i .snd (extra tt) = refl
    start-path : L.connecting .fst ST.∣ entry ∣₂ ≡ ST.∣ C.cone-to-map (arrow .fst) Y (step i0) ∣₂
    start-path = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (suc d)) (funExt λ where
      (inl tt) → refl
      (inr (real (u , z))) → refl
      (inr (extra tt)) → refl
      (push (real (u , b)) k) → λ i → first u b i k
      (push (extra tt) k) → λ i → EM→ΩEM+1-0ₖ {G = G} d i k))
  abstract
    normalizes : L.connecting .fst ST.∣ entry ∣₂ ≡ ST.∣ representative ∣₂
    normalizes = start-path ∙ cong (λ i → ST.∣ C.cone-to-map (arrow .fst) Y i ∣₂) (λ i → step i)
      ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (suc d)) (funExt λ where
        (inl tt) → refl
        (inr (real _)) → refl
        (inr (extra tt)) → refl
        (push (real _) k) → refl
        (push (extra tt) k) → refl))
