{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TensorSlant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; compIso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (snotz; injSuc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.HITs.Susp using (north; south; merid; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (IsoΩSphereMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Unit using (GroupIsoUnitGroup→isContr)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sᵐ≅0)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (leftDistr-⌣; ⌣ₖ-0ₖ)
open import Cubical.ZCohomology.Properties
  using (Iso-Kn-ΩKn+1; Kn≃ΩKn+1; Kn→ΩKn+1; Kn→ΩKn+10ₖ; isHomogeneousKn)

S = S₊ 2
Pair = S × S
u : S → coHomK 2
u = Tr.∣_∣ₕ

-- Cup with the universal two-class is the double adjoint of the
-- Eilenberg–Mac Lane loop equivalences, before set truncation.
private
  opaque
    chart : Iso (coHomK 4) (S₊∙ 2 →∙ coHomK-ptd 6)
    chart = compIso (Iso-Kn-ΩKn+1 4)
      (compIso (IsoΩSphereMap {A = coHomK-ptd 5} 1)
        (compIso (pre∘∙equiv {A = S₊∙ 1} {B = coHomK-ptd 5} {C = Ω (coHomK-ptd 6)}
          (Kn≃ΩKn+1 , Kn→ΩKn+10ₖ 5)) (ΩSuspAdjointIso {A = S₊∙ 1} {B = coHomK-ptd 6})))

    reads : (v : coHomK 4) (x : S) → fst (Iso.fun chart v) x ≡ u x ⌣ₖ v
    reads v north = refl
    reads v south = refl
    reads v (merid a i) j = Kn→ΩKn+1 5 (step a j) i
      where
      step : (a : S₊ 1) → fst (Iso.fun (IsoΩSphereMap {A = coHomK-ptd 5} 1)
        (Kn→ΩKn+1 4 v)) a ≡ _⌣ₖ_ {n = 1} {m = 4} Tr.∣ a ∣ₕ v
      step base = refl
      step (loop i) = refl

    inject : (v : coHomK 4) → ((x : S) → u x ⌣ₖ v ≡ 0ₖ 6) → v ≡ 0ₖ 4
    inject v q = sym (Iso.ret chart v) ∙ cong (Iso.inv chart)
      (→∙Homogeneous≡ (isHomogeneousKn 6) (funExt λ x → reads v x ∙ q x
        ∙ sym (⌣ₖ-0ₖ 2 4 (u x)) ∙ sym (reads (0ₖ 4) x))) ∙ Iso.ret chart (0ₖ 4)

module Product (Y : Type₀) (small : isContr (coHom 6 Y)) where
  letter : coHom 2 (S × Y)
  letter = ST.∣ (λ z → u (fst z)) ∣₂

  add : GroupHom (coHomGr 4 Y) (coHomGr 6 (S × Y))
  fst add a = letter ⌣ coHomFun 4 snd a
  snd add = makeIsGroupHom (λ x y → cong (letter ⌣_)
    (IsGroupHom.pres· (snd (coHomMorph 4 snd)) x y) ∙ leftDistr-⌣ 2 4 letter _ _)

  private
    abstract
      mono : isInjective add
      mono = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ f p →
        PT.rec (ST.squash₂ _ _) (λ q → cong ST.∣_∣₂ (funExt λ y →
          inject (f y) (λ x → funExt⁻ q (x , y)))) (Iso.fun ST.PathIdTrunc₀Iso p)

      onto : isSurjective add
      onto = ST.elim (λ _ → isProp→isSet PT.squash₁) λ f → PT.map
        (λ q → ST.∣ read f q ∣₂ , cong ST.∣_∣₂ (funExt λ { (x , y) →
          sym (reads (read f q y) x) ∙ cong (λ g → fst g x) (Iso.sec chart (slice f q y)) }))
        (Iso.fun ST.PathIdTrunc₀Iso
          (isContr→isProp small ST.∣ (λ y → f (north , y)) ∣₂ (0ₕ 6)))
        where
        slice : (f : S × Y → coHomK 6) → Path (Y → coHomK 6) (λ y → f (north , y)) (λ _ → 0ₖ 6) →
          Y → S₊∙ 2 →∙ coHomK-ptd 6
        slice f q y = (λ x → f (x , y)) , funExt⁻ q y
        read : (f : S × Y → coHomK 6) → Path (Y → coHomK 6) (λ y → f (north , y)) (λ _ → 0ₖ 6) → Y → coHomK 4
        read f q y = Iso.inv chart (slice f q y)

    bij : BijectionIso (coHomGr 4 Y) (coHomGr 6 (S × Y))
    BijectionIso.fun bij = add
    BijectionIso.inj bij = mono
    BijectionIso.surj bij = onto

  extend : GroupEquiv (coHomGr 4 Y) (coHomGr 6 (S × Y))
  extend = BijectionIsoToGroupEquiv bij

private
  sphere : isContr (coHom 6 S)
  sphere = GroupIsoUnitGroup→isContr (invGroupIso (Hⁿ-Sᵐ≅0 5 1 (λ h → snotz (injSuc h))))

  empty-four : isContr (coHom 4 S)
  empty-four = GroupIsoUnitGroup→isContr (invGroupIso (Hⁿ-Sᵐ≅0 3 1 (λ h → snotz (injSuc h))))

  open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
  empty-six : isContr (coHom 6 Pair)
  empty-six = isOfHLevelRespectEquiv 0 (fst (Product.extend S sphere)) empty-four

top : GroupEquiv (coHomGr 4 Pair) (coHomGr 6 (S × Pair))
top = Product.extend Pair empty-six
