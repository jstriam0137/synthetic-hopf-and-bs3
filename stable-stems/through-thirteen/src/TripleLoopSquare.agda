{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleLoopSquare where

-- Compare the two-cell cone with the full James model and then
-- loop twice. A Steenrod square on a triple loop space can be
-- detected entirely on this smaller space in the indicated range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Foundations.Equiv using (idEquiv; _≃_)
open import Cubical.Foundations.HLevels using (isOfHLevelPath')
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join; IsoSphereJoin)
open import Cubical.HITs.Pushout using (pushoutEquiv; cofib∙)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω; Ω^→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙; coHomHom∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
import StemSeven.RimRunSquare as Rim
import FiberGap

module Comparison (r : ℕ) where
  module A = Rim.At r
  module M = A.M
  C = cofib∙ (fst A.W.w)
  cell : typ C ≃ typ M.stage
  cell = pushoutEquiv _ _ _ _
    (isoToEquiv (invIso (IsoSphereJoin (suc r) (suc r))))
    (idEquiv Unit) (idEquiv (typ M.X)) refl
    (funExt (λ s → sym (A.fold-to-pre (sphere→Join (suc r) (suc r) s))))

  model : C →∙ Ω M.Y
  model = M.read ∘∙ (fst cell , refl)

  abstract
    connected : isConnectedFun (3 · M.d) (fst model)
    connected = isConnectedComp _ _ _ M.read-connected (isEquiv→isConnected _ (snd cell) _)

  loops = Ω^→ 2 model

  abstract
    loop-connected : isConnectedFun ((3 · M.d) ∸ 2) (fst loops)
    loop-connected = isConnectedΩ^→ _ 2 model connected

H : ℕ → Pointed₀ → Type₀
H n X = coHomRed n ℤ/2 X
Detected : ℕ → ℕ → Pointed₀ → Type₀
Detected n i X = Σ[ u ∈ H n X ] ¬ (SqRed⁺ n i u ≡ 0ₕ∙ (n + i))

module Pull {X Y : Pointed₀} (f : X →∙ Y) where
  open FiberGap.With ℤ/2
  abstract
    reflect : (d : ℕ) → isConnectedFun (suc d) (fst f) → (u : H d Y) →
      coHomFun∙ d f u ≡ 0ₕ∙ d → u ≡ 0ₕ∙ d
    reflect d conn = S.elim (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → S.squash₂ _ _))
      λ g p → T.rec (S.squash₂ _ _) (λ t → cong S.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousEM d) (funExt (Iso.inv (elim.isIsoPrecompose (fst f) (suc d)
          (λ y → (fst g y ≡ o d) , isOfHLevelPath' (suc d) (hLevelEM ℤ/2 d) _ _) conn)
          (funExt⁻ (cong fst t)))))) (Iso.fun S.PathIdTrunc₀Iso p)

    pull : (n i : ℕ) → isConnectedFun (suc (n + i)) (fst f) → Detected n i Y → Detected n i X
    pull n i conn (x , nz) = coHomFun∙ n f x , λ z →
      nz (reflect _ conn _ (SqRed⁺-natural n i f x ∙ z))

  module Extension (n : ℕ) (conn : isConnectedFun (2 + n) (fst f)) where
    private
      e = elim.isIsoPrecompose (fst f) (2 + n) (λ _ → EM ℤ/2 n , hLevelEM ℤ/2 n) conn
      extend : (X →∙ EM∙ ℤ/2 n) → Y →∙ EM∙ ℤ/2 n
      extend g = let h = Iso.inv e (fst g) in h , cong h (sym (snd f))
        ∙ funExt⁻ (Iso.sec e (fst g)) (pt X) ∙ snd g

    lift-class : H n X → H n Y
    lift-class = S.map extend

    abstract
      restrict : (x : H n X) → coHomFun∙ n f (lift-class x) ≡ x
      restrict = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousEM n) (Iso.sec e (fst g)))

      push : (i : ℕ) → Detected n i X → Detected n i Y
      push i (x , nz) = lift-class x , λ p → nz (cong (SqRed⁺ n i) (sym (restrict x))
        ∙ sym (SqRed⁺-natural n i f (lift-class x))
        ∙ cong (coHomFun∙ (n + i) f) p ∙ IsGroupHom.pres1 (snd (coHomHom∙ {G = ℤ/2} (n + i) f)))

module At (r : ℕ) where
  open Comparison r
  abstract
    detect : (n i : ℕ) → suc (n + i) ≤ ((3 · M.d) ∸ 2) →
      Detected n i (Ω (Ω (Ω M.Y))) → Detected n i (Ω (Ω C))
    detect n i bound = Pull.pull loops n i (isConnectedFun≤ _ _ _ bound loop-connected)

    extend : (n i : ℕ) → (2 + n) ≤ ((3 · M.d) ∸ 2) →
      Detected n i (Ω (Ω C)) → Detected n i (Ω (Ω (Ω M.Y)))
    extend n i bound = Pull.Extension.push loops n (isConnectedFun≤ _ _ _ bound loop-connected) i
