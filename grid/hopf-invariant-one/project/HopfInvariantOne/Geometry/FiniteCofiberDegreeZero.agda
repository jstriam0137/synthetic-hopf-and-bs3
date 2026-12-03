{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.FiniteCofiberDegreeZero where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop; Σ-cong-equiv-snd)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (Ker; Im)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Algebra.FiniteKernelExtension as Ext

module At {A B : Pointed₀} (f : A →∙ B) (G : AbGroup ℓ-zero) where
  module L = LES.Sequence f G 0
  Y = L.C.Cofiber
  Z = EM∙ G 0
  q = L.E.quotient-pullback
  r = L.E.restriction
  v = L.connecting
  private
    setZ = AbGroupStr.is-set (G .snd)
    map-set : isSet (B →∙ Z)
    map-set = isSetΣ (isSetΠ λ _ → setZ) λ _ → isProp→isSet (setZ _ _)
    distinguish : (h k : Y →∙ Z) → h ∘∙ L.C.quotient ≡ k ∘∙ L.C.quotient → h ≡ k
    distinguish h k e = Σ≡Prop (λ _ → setZ _ _) (funExt all)
      where
      all : (y : typ Y) → h .fst y ≡ k .fst y
      all (inl tt) = h .snd ∙ sym (k .snd)
      all (inr x) = cong (λ t → t .fst x) e
      all (push x j) = isProp→PathP (λ b → setZ (h .fst (push x b)) (k .fst (push x b)))
        (all (inl tt)) (all (inr (f .fst x))) j

    mono : (x y : coHomRed 0 G Y) → q .fst x ≡ q .fst y → x ≡ y
    mono = ST.elim2 (λ _ _ → isSetΠ λ _ → isProp→isSet (ST.squash₂ _ _))
      λ h k p → cong ST.∣_∣₂ (distinguish h k (cong (ST.rec map-set (λ a → a)) p))

    image : coHomRed 0 G Y ≃ Im q
    image = projection , isEmbedding×isSurjection→isEquiv
      (injEmbedding is-set (λ {a} {b} p → mono a b (cong fst p)) ,
       λ y → PT.map (λ p → p .fst , Σ≡Prop (λ _ → PT.squash₁) (p .snd)) (y .snd))
      where
      projection = Ext.At.cover {X = coHomRedGr 0 G Y} {C = coHomRedGr 0 G B} q
      is-set : isSet (Im q)
      is-set = isSetΣ ST.squash₂ (λ _ → isProp→isSet PT.squash₁)

  finite-stage : isFinSet (coHomRed 0 G Y) → isFinSet (coHomRed 0 G A) → isFinSet (coHomRed 1 G Y) → isFinSet (coHomRed 0 G B)
  finite-stage fl fa fu = Ext.At.finite {X = coHomRedGr 0 G B} {C = coHomRedGr 0 G A} r
    (EquivPresIsFinSet (compEquiv image im-ker) fl)
    (EquivPresIsFinSet ker-im (isFinSetFiber (_ , fa) (_ , fu) (v .fst) _))
    where
    im-ker : Im q ≃ Ker r
    im-ker = Σ-cong-equiv-snd λ x → propBiimpl→Equiv PT.squash₁ (ST.squash₂ _ _)
      (L.E.image-to-kernel x) (L.E.kernel-to-image x)
    ker-im : Ker v ≃ Im r
    ker-im = Σ-cong-equiv-snd λ x → propBiimpl→Equiv (ST.squash₂ _ _) PT.squash₁
      (L.kernel-connecting-image-restriction x) (L.image-restriction-kernel-connecting x)
