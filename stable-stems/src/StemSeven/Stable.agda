{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Stable where

open import Cubical.Foundations.Prelude

private
  module AdjointComparison where
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Susp using (ΩSuspAdjointIso; toSusp; toSuspPointed)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap
      using (botᵣIso; botᵣ⁻; hom-botᵣ⁻'; suspMap)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties
      using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
    open import StemSeven.TruncationComparison using (unit₉; comparison)

    stage₉ : Pointed₀
    stage₉ = Tr.hLevelTrunc∙ 18 (S₊∙ 9)

    unit₈ : S₊∙ 8 →∙ Ω stage₉
    unit₈ = Ω→ unit₉ ∘∙ toSuspPointed (S₊∙ 8)

    private
      G = π'Gr 15 stage₉
      H = π'Gr 14 (Ω stage₉)
      adj = isoToEquiv (ST.setTruncIso (invIso (ΩSuspAdjointIso {A = S₊∙ 15} {B = stage₉})))

      -- Cubical proves that adjunction preserves addition for suspension targets.
      -- Transport that result to the truncation via naturality.
      before : GroupHom (π'Gr 15 (S₊∙ 9)) (π'Gr 14 (Ω (S₊∙ 9)))
      before = ST.map (botᵣ⁻ {A = S₊∙ 8} 15) , makeIsGroupHom
        (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
          (λ f g → cong ST.∣_∣₂ (hom-botᵣ⁻' {A = S₊∙ 8} 14 f g)))

      after = compGroupHom before (π'∘∙Hom 14 (Ω→ unit₉))

      natural : (x : fst (π'Gr 15 (S₊∙ 9))) →
        fst adj (fst (fst comparison) x) ≡ fst after x
      natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt λ a → Ω→∘ unit₉ f (toSusp (S₊∙ 15) a)))

      via = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv comparison)) after

      agree : fst via ≡ fst adj
      agree = funExt λ x → sym (natural (invEq (fst comparison) x))
        ∙ cong (fst adj) (secEq (fst comparison) x)

    adjunction : GroupEquiv (π'Gr 15 stage₉) (π'Gr 14 (Ω stage₉))
    adjunction = adj , subst (λ f → IsGroupHom (snd G) f (snd H)) agree (snd via)

    on-suspension : (h : S₊∙ 15 →∙ S₊∙ 8) →
      fst (fst adjunction) ST.∣ unit₉ ∘∙ suspMap 14 h ∣₂ ≡ ST.∣ unit₈ ∘∙ h ∣₂
    on-suspension h = natural ST.∣ suspMap 14 h ∣₂
      ∙ cong ST.∣_∣₂
          (cong (Ω→ unit₉ ∘∙_) (Iso.ret (botᵣIso {A = S₊∙ 8} 15) (toSuspPointed (S₊∙ 8) ∘∙ h))
           ∙ sym (∘∙-assoc (Ω→ unit₉) (toSuspPointed (S₊∙ 8)) h))

open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import StemSeven.Projection using (Projection; G)
open import StemSeven.SphereSection public
open AdjointComparison using (unit₈; adjunction; on-suspension)
open import StemSeven.TruncationComparison using (comparison)

K = π₇ˢ sphere≤7
bridge : GroupEquiv G K
bridge = compGroupEquiv (compGroupEquiv comparison adjunction) (invGroupEquiv (read₈ sphere≤7))

-- An intrinsic representative at level eight, without suspending the input.
stabilize : Projection → fst K
stabilize f = fst (fst (invGroupEquiv (read₈ sphere≤7))) ∣ unit₈ ∘∙ f ∣₂

abstract
  read-class : (f : Projection) → fst (fst (read₈ sphere≤7)) (stabilize f) ≡ ∣ unit₈ ∘∙ f ∣₂
  read-class f = secEq (fst (read₈ sphere≤7)) ∣ unit₈ ∘∙ f ∣₂

  comparison-path : (f : Projection) → fst (fst bridge) ∣ suspMap 14 f ∣₂ ≡ stabilize f
  comparison-path f = cong (fst (fst (invGroupEquiv (read₈ sphere≤7)))) (on-suspension f)

to-spectrum : GroupEquiv (ℤGroup/ 240) G → GroupEquiv (ℤGroup/ 240) K
to-spectrum i = compGroupEquiv i bridge

from-spectrum : GroupEquiv (ℤGroup/ 240) K → GroupEquiv (ℤGroup/ 240) G
from-spectrum i = compGroupEquiv i (invGroupEquiv bridge)

at-one : (f : Projection) (i : GroupEquiv (ℤGroup/ 240) G)
  → fst (fst i) (1 , tt) ≡ ∣ suspMap 14 f ∣₂
  → fst (fst (to-spectrum i)) (1 , tt) ≡ stabilize f
at-one f i p = cong (fst (fst bridge)) p ∙ comparison-path f
