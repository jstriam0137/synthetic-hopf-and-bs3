{-# OPTIONS --safe --cubical --guardedness #-}
module RealTowerComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; false; module BoolReflection)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.NatMinusOne using (ℕ→ℕ₋₁)
open import Cubical.Data.Sigma
open import Cubical.Data.Sequence.Base
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Functions.Fibration as Fib
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.RPn.Base as RP
import Cubical.HITs.SequentialColimit as Colim
open import LowerProjectiveTowers using (module Real)

B = RP.2-EltType₀
base = RP.Bool*
Standard : ℕ → Type₀
Standard n = RP.RP (ℕ→ℕ₋₁ n)
classify : (n : ℕ) → Standard n → B
classify n = RP.cov⁻¹ (ℕ→ℕ₋₁ n)

private
  read : (X : B) → (base ≡ X) → X .fst
  read X p = transport (cong fst p) false
  read-equiv : (X : B) → (base ≡ X) ≃ X .fst
  read-equiv X .fst = read X
  read-equiv X .snd = PT.rec (isPropIsEquiv _)
    (λ e → subst (λ Y → isEquiv (read Y)) (Σ≡Prop (λ _ → PT.squash₁) (ua (invEquiv e))) at-base) (X .snd)
    where
    at-base : isEquiv (read base)
    at-base = compEquiv (invEquiv (Σ≡PropEquiv (λ _ → PT.squash₁))) (invEquiv BoolReflection.reflectEquiv) .snd

module Step (n : ℕ) (b : B) where
  private
    A = Standard n
    cover : A → Type₀
    cover x = classify n x .fst
    fibre = fiber (classify n) b
    paths = base ≡ b
    total = Σ A cover
    tip : total → Unit
    tip _ = tt
    Y : Standard (suc n) → Type₁
    Y z = classify (suc n) z ≡ b

    cap : (x : A) → cover x → base ≡ classify n x
    cap x y = sym (cong (classify (suc n)) (P.push (x , y)))

    cap-read : (x : A) (y : cover x) → read (classify n x) (cap x y) ≡ y
    cap-read x y = cong (λ p → transport (sym p) false)
        (cong ua (equivEq {e = RP.⊕*.Equivʳ X y} {f = invEquiv (mark .fst)} refl) ∙ uaInvEquiv (mark .fst))
      ∙ uaβ (mark .fst) false ∙ mark .snd
      where
      X = classify n x
      mark = RP.isContr-2-EltPointedEquiv (X .fst , y , X .snd) .fst

    cap-equiv : (x : A) → cover x ≃ (base ≡ classify n x)
    cap-equiv x = cap x , subst isEquiv (sym (funExt λ y → sym (retEq (read-equiv (classify n x)) (cap x y))
      ∙ cong (invEq (read-equiv (classify n x))) (cap-read x y))) (invEquiv (read-equiv (classify n x)) .snd)

    middle : (Σ[ w ∈ total ] (classify n (w .fst) ≡ b)) ≃ (fibre × paths)
    middle = compEquiv swap-fibre (Σ-cong-equiv-snd (λ z → compEquiv (cap-equiv (z .fst)) (compPathrEquiv (z .snd))))
      where
      swap-fibre : (Σ[ w ∈ total ] (classify n (w .fst) ≡ b)) ≃ (Σ[ z ∈ fibre ] cover (z .fst))
      swap-fibre = isoToEquiv (iso (λ { ((x , y) , q) → (x , q) , y })
        (λ { ((x , q) , y) → (x , y) , q }) (λ _ → refl) (λ _ → refl))

    top : (Σ Unit (λ _ → paths)) ≃ paths
    top = isoToEquiv (iso snd (λ q → tt , q) (λ _ → refl) (λ _ → refl))

    move-left : ∀ {ℓ} {X : Type ℓ} {a c d : X} (p : a ≡ c) (q : a ≡ d)
      → subst (_≡ d) p q ≡ sym p ∙ q
    move-left p q = J (λ c p → subst (_≡ _) p q ≡ sym p ∙ q) (substRefl {B = _≡ _} q ∙ lUnit q) p

  split : fiber (classify (suc n)) b ≃ Jn.join fibre paths
  split = compEquiv (P.ΣPushout≃PushoutΣ fst tip Y)
    (compEquiv (P.pushoutEquiv (P.PushoutΣL fst tip Y) (P.PushoutΣR fst tip Y) fst snd middle
      (idEquiv fibre) top refl (funExt λ { ((x , y) , q) → move-left (sym (cap x y)) q }))
      (Jn.joinPushout≃join fibre paths))

  on-inclusion : (x : A) (q : classify n x ≡ b) → split .fst (P.inl x , q) ≡ Jn.inl (x , q)
  on-inclusion x q = refl

private
  initial : (b : B) → fiber (classify zero) b ≃ (base ≡ b)
  initial b = isoToEquiv (iso f (λ p → P.inr tt , p) (λ _ → refl) g)
    where
    f : fiber (classify zero) b → base ≡ b
    f (P.inr tt , p) = p
    g : (x : fiber (classify zero) b) → (P.inr tt , f x) ≡ x
    g (P.inr tt , p) = refl

coordinates : (n : ℕ) (b : B) → fiber (classify n) b ≃ Real.Stage.coordinates n b
coordinates zero b = initial b
coordinates (suc n) b = compEquiv (Step.split n b)
  (isoToEquiv (Jn.Iso→joinIso (equivToIso (coordinates n b)) idIso))

stage : (n : ℕ) → Standard n ≃ Real.Stage.HP n
stage n = compEquiv (Fib.totalEquiv (classify n)) (Σ-cong-equiv-snd (coordinates n))

inclusions : (n : ℕ) (x : Standard n)
  → stage (suc n) .fst (P.inl x) ≡ Real.Stage.inclusion n (stage n .fst x)
inclusions n x = refl

classifiers : (n : ℕ) (x : Standard n) → Real.Stage.classifier n (stage n .fst x) ≡ classify n x
classifiers n x = refl

tautological : (n : ℕ) (x : Standard n) → Real.Stage.principal n (stage n .fst x) ≃ classify n x .fst
tautological n x = read-equiv (classify n x)

standard-sequence : Sequence ℓ-zero
standard-sequence .Sequence.obj = Standard
standard-sequence .Sequence.map = P.inl

-- The library colimit equivalence takes sequences in one universe.
-- Lifting the small RP stages only changes the universe of the diagram.
private
  large : Sequence (ℓ-suc ℓ-zero)
  large .Sequence.obj n = Lift (ℓ-suc ℓ-zero) (Standard n)
  large .Sequence.map (lift x) = lift (P.inl x)

  raise : Iso (Colim.SeqColim standard-sequence) (Colim.SeqColim large)
  raise .Iso.fun (Colim.incl x) = Colim.incl (lift x)
  raise .Iso.fun (Colim.push x i) = Colim.push (lift x) i
  raise .Iso.inv (Colim.incl (lift x)) = Colim.incl x
  raise .Iso.inv (Colim.push (lift x) i) = Colim.push x i
  raise .Iso.sec (Colim.incl (lift x)) = refl
  raise .Iso.sec (Colim.push (lift x) i) = refl
  raise .Iso.ret (Colim.incl x) = refl
  raise .Iso.ret (Colim.push x i) = refl

  large-stages : SequenceIso large Real.Stage.InfiniteDiagram.TotalSequence
  large-stages .fst n = compIso (invIso LiftIso) (equivToIso (stage n))
  large-stages .snd n (lift x) = sym (inclusions n x)

standard-colimit : Colim.SeqColim standard-sequence ≃ B
standard-colimit = compEquiv (isoToEquiv (compIso raise (Colim.sequenceIso→ColimIso large-stages)))
  Real.Limit.infinity-equiv

at-stage : (n : ℕ) (x : Standard n) → standard-colimit .fst (Colim.incl {n = n} x) ≡ classify n x
at-stage n x = refl

standard-colimit-pointed : (Colim.SeqColim standard-sequence , Colim.incl {n = 0} (P.inr tt)) ≃∙ (B , base)
standard-colimit-pointed = standard-colimit , refl
