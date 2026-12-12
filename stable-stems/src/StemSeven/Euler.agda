{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
-- Adapted from QuaternionicEuler in the third-stem proof.
module StemSeven.Euler where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (ua)
import Cubical.Data.Empty
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (snotz; injSuc)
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

sphere-paths : (x y : S₊ 8) → ST.∥ x ≡ y ∥₂
sphere-paths x y = Iso.inv setTruncTrunc2Iso (fst (isConnectedSubtr 2 6 (isConnectedPathSⁿ 7 x y)))

module Bundle (D : S₊ 8 → Type₀) (q : Iso (D north) (S₊ 7))
              (total : Σ (S₊ 8) D ≃ S₊ 15) where
  module Seq = Gysin (S₊∙ 8) D sphere-paths 8 (congSuspIso q) refl

  private
   abstract
    vanish : (m : ℕ) → (m ≡ 14 → Cubical.Data.Empty.⊥) → isContr (coHom (suc m) Seq.E')
    vanish m neq = subst (λ E → isContr (coHom (suc m) E)) (sym (ua total))
      (GroupIsoUnitGroup→isContr (invGroupIso (Hⁿ-Sᵐ≅0 m 14 neq)))

    H⁷ : isContr (coHom 7 Seq.E')
    H⁷ = vanish 6 (λ p → snotz (sym (injSuc (injSuc (injSuc (injSuc (injSuc (injSuc p))))))))
    H⁸ : isContr (coHom 8 Seq.E')
    H⁸ = vanish 7 (λ p → snotz (sym (injSuc (injSuc (injSuc (injSuc (injSuc (injSuc (injSuc p)))))))))

    restrict : isEquiv (fst (Seq.cofibSeq.j* 8))
    restrict = SES→isEquiv {L = coHomGr 7 Seq.E'} {R = coHomGr 8 Seq.E'}
      {H = coHomGr 8 (S₊ 8)} (isContr→≡UnitGroup {G = coHomGr 7 Seq.E'} H⁷)
      (isContr→≡UnitGroup {G = coHomGr 8 Seq.E'} H⁸)
      (Seq.E-susp 7) (Seq.cofibSeq.j* 8) (Seq.p-hom 8)
      (Seq.Ker-j⊂Im-Susp 7) (Seq.cofibSeq.Ker-p⊂Im-j 8)

    thom-then-restrict : isEquiv (fst (Seq.ϕ∘j 0))
    thom-then-restrict = snd (compEquiv (fst (Seq.ϕ 0)) (fst (Seq.cofibSeq.j* 8) , restrict))

  cup-euler : GroupEquiv (coHomGr 0 (S₊ 8)) (coHomGr 8 (S₊ 8))
  fst (fst cup-euler) = fst (Seq.⌣-hom 0)
  snd (fst cup-euler) = subst (λ m → isEquiv (fst m)) (Seq.ϕ∘j≡ 0) thom-then-restrict
  snd cup-euler = snd (Seq.⌣-hom 0)

  private
    coordinate = compGroupIso (GroupEquiv→GroupIso (invGroupEquiv cup-euler)) (H⁰-Sⁿ≅ℤ 7)

  euler-at-one : Iso.fun (fst coordinate) Seq.e ≡ pos 1
  euler-at-one = cong (Iso.fun (fst (H⁰-Sⁿ≅ℤ 7)))
    (cong (invEq (fst cup-euler)) (sym (rUnit⌣ 8 Seq.e)) ∙ retEq (fst cup-euler) 1⌣)

  euler-generates : isGenerator≃ℤ (coHomGr 8 (S₊ 8)) Seq.e
  euler-generates = coordinate , cong abs euler-at-one
