{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.UniversalTransgressionCoefficients where

-- The two F₂ lines and the intervening vanishing columns in the actual
-- based-path fibration of K(F₂,n+2). The middle-column vanishing persists
-- through all derived pages, independently of any cohomology basis claim.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; idGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Connected using (H⁰conn)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; EM; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM; EM≃ΩEM+1∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Serre.ConnectedLifting as L
import HopfInvariantOne.Serre.MappingPages as P
import HopfInvariantOne.Serre.PathFibrationConvergence as PF
import HopfInvariantOne.Serre.HomologyEquivalence as H
open import HopfInvariantOne.Geometry.EMModTwoEndomorphisms using (K; module Fundamental)

abstract
  below-connectivity : ∀ {ℓ ℓ'} (X : Pointed ℓ) (G : AbGroup ℓ') (p : ℕ)
    → isConnected (3 + p) (typ X) → isContr (coHom (suc p) G (typ X))
  below-connectivity X G p connected = isOfHLevelRespectEquiv 0
    (invEquiv (coHom≅coHomRed p G X .fst))
    (ST.isContr→isContrSetTrunc (const∙ X (EM∙ G (suc p)) , contracts))
    where
    contracts : (h : X →∙ EM∙ G (suc p)) → const∙ X (EM∙ G (suc p)) ≡ h
    contracts h = →∙Homogeneous≡ (isHomogeneousEM (suc p))
      (funExt (Iso.inv (L.Sections.evaluation-iso X (2 + p) connected
        (λ x → pt (EM∙ G (suc p)) ≡ h .fst x)
        (λ x → isOfHLevelPath' (2 + p) (hLevelEM G (suc p)) _ _)) (sym (h .snd))))

  equiv-from-path : {ℓ : Level} {A B : AbGroup ℓ} → A ≡ B → AbGroupEquiv A B
  equiv-from-path {A = A} = J (λ B _ → AbGroupEquiv A B) idGroupEquiv

module Universal (n : ℕ) where
  B : Pointed₀
  B = K (2 + n)
  base-connected : isConnected (3 + n) (typ B)
  base-connected = isConnectedEM (2 + n)
  simply-connected : isConnected 3 (typ B)
  simply-connected = isConnectedSubtr 3 n (subst (λ k → isConnected k (typ B)) (+-comm 3 n) base-connected)
  base-connected₂ : isConnected 2 (typ B)
  base-connected₂ = isConnectedSubtr 2 1 simply-connected
  loop-path : K (suc n) ≡ Ω B
  loop-path = EM≃ΩEM+1∙ (suc n)
  loop-connected₂ : isConnected 2 (typ (Ω B))
  loop-connected₂ = subst (λ X → isConnected 2 (typ X)) loop-path
    (isConnectedSubtr 2 n (subst (λ k → isConnected k (typ (K (suc n)))) (+-comm 2 n) (isConnectedEM (suc n))))
  module F = PF.Construction B ℤ/2 using (PathFiber; Entry)
  module I = P.InitialCoefficients B simply-connected F.PathFiber ℤ/2 using (coefficient-equivalence)
  module All = P.Construction (typ B) F.PathFiber ℤ/2 using (module D)

  abstract
    left-line : (t : ℕ) → AbGroupEquiv (F.Entry 0 0 (suc n) t) ℤ/2
    left-line t = compGroupEquiv (I.coefficient-equivalence 0 (suc n) t)
      (compGroupEquiv (H⁰conn base-connected₂ (coHomGr (suc n) ℤ/2 (typ (Ω B))))
        (subst (λ X → AbGroupEquiv (coHomGr (suc n) ℤ/2 (typ X)) ℤ/2)
          loop-path (Fundamental.group-line n)))

    bottom-line : (t : ℕ) → AbGroupEquiv (F.Entry 0 (2 + n) 0 t) ℤ/2
    bottom-line t = compGroupEquiv (I.coefficient-equivalence (2 + n) 0 t)
      (compGroupEquiv
        (equiv-from-path (cong (λ G → coHomGr (2 + n) G (typ B))
          (AbGroupPath _ _ .fst (H⁰conn loop-connected₂ ℤ/2))))
        (Fundamental.group-line (suc n)))

    initial-empty-column : (p b t : ℕ) → p ≤ n → isContr (F.Entry 0 (suc p) b t .fst)
    initial-empty-column p b t bound = isOfHLevelRespectEquiv 0
      (invEquiv (I.coefficient-equivalence (suc p) b t .fst))
      (below-connectivity B (coHomGr b ℤ/2 (typ (Ω B))) p
        (PF.connected-monotone (3 + p) (3 + n) (≤-+ˡ {k = 3} bound) base-connected))

  empty-column : (r p b t : ℕ) → p ≤ n → isContr (F.Entry r (suc p) b t .fst)
  empty-column zero = initial-empty-column
  empty-column (suc r) p b t bound = isOfHLevelRespectEquiv 0
    (All.D.actual-quotient r ((3 + (t + suc p)) + b) (3 + (t + suc p)) t .fst)
    (H.middle-contractible (All.D.T.complex r ((3 + (t + suc p)) + b) (3 + (t + suc p)) t)
      (empty-column r p b (suc t) bound))
