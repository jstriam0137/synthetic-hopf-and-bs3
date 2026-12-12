{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module QuaternionicEuler where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (ua)
import Cubical.Data.Empty
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.Data.Nat.Base using (ℕ; suc; predℕ)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.HITs.Sn using (S₊; S₊∙; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (north; congSuspIso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Sn
open import Cubical.ZCohomology.Gysin using (module Gysin)
open import Cubical.ZCohomology.RingStructure.RingLaws using (1⌣; rUnit⌣)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (isGenerator≃ℤ)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (SES→isEquiv)
open import Cubical.Algebra.Group.Instances.Unit using (GroupIsoUnitGroup→isContr; isContr→≡UnitGroup)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)

sphere-paths : (x y : S₊ 4) → ST.∥ x ≡ y ∥₂
sphere-paths x y = Iso.inv setTruncTrunc2Iso (fst (isConnectedSubtr 2 2 (isConnectedPathSⁿ 3 x y)))

module Bundle (D : S₊ 4 → Type₀) (q : Iso (D north) (S₊ 3))
              (total : Σ (S₊ 4) D ≃ S₊ 7) where
  module Seq = Gysin (S₊∙ 4) D sphere-paths 4 (congSuspIso q) refl

  private
   abstract
    vanish : (m : ℕ) → (m ≡ 6 → Cubical.Data.Empty.⊥) → isContr (coHom (suc m) Seq.E')
    vanish m neq = subst (λ E → isContr (coHom (suc m) E)) (sym (ua total))
      (GroupIsoUnitGroup→isContr (invGroupIso (Hⁿ-Sᵐ≅0 m 6 neq)))

    H³ : isContr (coHom 3 Seq.E')
    H³ = vanish 2 (λ p → snotz (sym (cong (λ n → predℕ (predℕ n)) p)))
    H⁴ : isContr (coHom 4 Seq.E')
    H⁴ = vanish 3 (λ p → snotz (sym (cong (λ n → predℕ (predℕ (predℕ n))) p)))

    restrict : isEquiv (fst (Seq.cofibSeq.j* 4))
    restrict = SES→isEquiv {L = coHomGr 3 Seq.E'} {R = coHomGr 4 Seq.E'}
      {H = coHomGr 4 (S₊ 4)} (isContr→≡UnitGroup {G = coHomGr 3 Seq.E'} H³)
      (isContr→≡UnitGroup {G = coHomGr 4 Seq.E'} H⁴)
      (Seq.E-susp 3) (Seq.cofibSeq.j* 4) (Seq.p-hom 4)
      (Seq.Ker-j⊂Im-Susp 3) (Seq.cofibSeq.Ker-p⊂Im-j 4)

    thom-then-restrict : isEquiv (fst (Seq.ϕ∘j 0))
    thom-then-restrict = snd (compEquiv (fst (Seq.ϕ 0)) (fst (Seq.cofibSeq.j* 4) , restrict))

  cup-euler : GroupEquiv (coHomGr 0 (S₊ 4)) (coHomGr 4 (S₊ 4))
  fst (fst cup-euler) = fst (Seq.⌣-hom 0)
  snd (fst cup-euler) = subst (λ m → isEquiv (fst m)) (Seq.ϕ∘j≡ 0) thom-then-restrict
  snd cup-euler = snd (Seq.⌣-hom 0)

  private
    coordinate = compGroupIso (GroupEquiv→GroupIso (invGroupEquiv cup-euler)) (H⁰-Sⁿ≅ℤ 3)

  euler-at-one : Iso.fun (fst coordinate) Seq.e ≡ pos 1
  euler-at-one = cong (Iso.fun (fst (H⁰-Sⁿ≅ℤ 3)))
    (cong (invEq (fst cup-euler)) (sym (rUnit⌣ 4 Seq.e)) ∙ retEq (fst cup-euler) 1⌣)

  euler-generates : isGenerator≃ℤ (coHomGr 4 (S₊ 4)) Seq.e
  euler-generates = coordinate , cong abs euler-at-one
