{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.LowerGeometry.MarkedConnectivity where

-- Connectedness of all three actual finite marking totals, obtained
-- from the checked finite transporter and the actual torsor paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.BS3.AxisFrames using (connected-sigma)
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.Frames as F

private
  marking-connected : (M : C.Base → Type₀) (m : M C.origin)
    → ((v : M C.origin) → Path (Σ C.Base M) (C.origin , m) (C.origin , v))
    → isConnected 2 (Σ C.Base M)
  marking-connected M m reaches .fst = Tr.∣ C.origin , m ∣
  marking-connected M m reaches .snd = Tr.elim
    (λ z → isOfHLevelPath 2 (Tr.isOfHLevelTrunc 2) _ _) (λ { (T , x) → all T x })
    where
    all : (T : C.Base) (x : M T)
      → Tr.∣_∣ₕ {n = 2} (C.origin , m) ≡ Tr.∣ T , x ∣
    all T = PT.rec (isPropΠ (λ _ → Tr.isOfHLevelTrunc 2 _ _))
      (λ p → subst (λ T → (x : M T) → Tr.∣_∣ₕ {n = 2} (C.origin , m) ≡ Tr.∣ T , x ∣) p
        (λ v → cong Tr.∣_∣ (reaches v))) (C.T.path-from-origin T)

axis : C.Axes C.origin
axis = invEq C.axes-at-origin A.z-axis

diagonal : O.Diagonals C.origin
diagonal = invEq O.diagonals-at-origin O.main-diagonal

flag-origin : Σ[ T ∈ C.Base ] C.Axes T × O.Diagonals T
flag-origin = C.origin , axis , diagonal

private

  move-axis : (r : R.Rotation) (v : C.Axes C.origin)
    → R.act-axis r A.z-axis ≡ C.axes-at-origin .fst v
    → subst C.Axes (C.T.turn r) axis ≡ v
  move-axis r v reaches = isoFunInjective (equivToIso C.axes-at-origin) _ _
    (C.axis-monodromy r axis
      ∙ cong (R.act-axis r) (secEq C.axes-at-origin A.z-axis) ∙ reaches)

  move-diagonal : (r : R.Rotation) (v : O.Diagonals C.origin)
    → O.diagonal-act r O.main-diagonal ≡ O.diagonals-at-origin .fst v
    → subst O.Diagonals (C.T.turn r) diagonal ≡ v
  move-diagonal r v reaches = isoFunInjective (equivToIso O.diagonals-at-origin) _ _
    (C.T.turn-on-coordinates O.diagonal-act r diagonal
      ∙ cong (O.diagonal-act r) (secEq O.diagonals-at-origin O.main-diagonal) ∙ reaches)

axis-base-connected : isConnected 2 (Σ C.Base C.Axes)
axis-base-connected = marking-connected C.Axes axis
  (λ v → ΣPathP (C.T.turn (O.transporter (C.axes-at-origin .fst v) O.main-diagonal) ,
    toPathP (move-axis _ v (cong fst (O.transporter-spec (C.axes-at-origin .fst v) O.main-diagonal)))))

diagonal-base-connected : isConnected 2 (Σ C.Base O.Diagonals)
diagonal-base-connected = marking-connected O.Diagonals diagonal
  (λ v → ΣPathP (C.T.turn (O.transporter A.z-axis (O.diagonals-at-origin .fst v)) ,
    toPathP (move-diagonal _ v (cong snd (O.transporter-spec A.z-axis (O.diagonals-at-origin .fst v))))))

flag-base-connected : isConnected 2 (Σ[ T ∈ C.Base ] C.Axes T × O.Diagonals T)
flag-base-connected = marking-connected (λ T → C.Axes T × O.Diagonals T) (axis , diagonal)
  (λ { (a , d) → ΣPathP (C.T.turn (O.transporter (C.axes-at-origin .fst a) (O.diagonals-at-origin .fst d)) ,
    toPathP (cong₂ _,_
      (move-axis _ a (cong fst (O.transporter-spec (C.axes-at-origin .fst a) (O.diagonals-at-origin .fst d))))
      (move-diagonal _ d (cong snd (O.transporter-spec (C.axes-at-origin .fst a) (O.diagonals-at-origin .fst d)))))) })

private
  reorder : (M : C.Base → Type₀)
    → Iso (Σ[ b ∈ Σ C.Base M ] F.FramesAt (b .fst))
      (Σ[ w ∈ F.Frames ] M (w .fst))
  reorder M .Iso.fun ((b , m) , w) = (b , w) , m
  reorder M .Iso.inv ((b , w) , m) = (b , m) , w
  reorder M .Iso.sec _ = refl
  reorder M .Iso.ret _ = refl

  total-connected : (M : C.Base → Type₀) → isConnected 2 (Σ C.Base M)
    → isConnected 2 (Σ[ w ∈ F.Frames ] M (w .fst))
  total-connected M connected = isConnectedRetractFromIso 2 (invIso (reorder M))
    (connected-sigma (λ b → F.FramesAt (b .fst)) 2 connected
      (λ b → F.frames-at-connected (b .fst)))

axis-connected : isConnected 2 F.Marks.Axial
axis-connected = total-connected C.Axes axis-base-connected

diagonal-connected : isConnected 2 F.Marks.DiagonalFrames
diagonal-connected = total-connected O.Diagonals diagonal-base-connected

flag-connected : isConnected 2 F.Marks.Flags
flag-connected = total-connected (λ T → C.Axes T × O.Diagonals T) flag-base-connected
