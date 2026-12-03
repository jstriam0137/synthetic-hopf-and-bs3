{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32ProjectiveCoefficientRead where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool using (Bool; true; false; _and_; true≢false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom; trivGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable as T
import HopfInvariantOne.Algebra.Degree32ProjectivePruning as Prune
import HopfInvariantOne.Algebra.ProjectiveCartanExpressions as E
import HopfInvariantOne.Geometry.Degree32ProjectiveCoordinate as Actual
import HopfInvariantOne.Geometry.Degree32ProjectiveWordPullback as W
import HopfInvariantOne.Geometry.Degree32ProjectiveProductExpansion as R
import HopfInvariantOne.Geometry.ProjectiveThreeFactorCartan as S
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
open Index
open R using (Product; Axis; label; degree; monomial; input)
module P = E.At Product Axis label using (apply; realize; word)
module Q = F.At Product using (Coordinates; cast)
G : ℕ → AbGroup ℓ-zero
G = λ d → coHomGr d ℤ/2 Product
H : ℕ → Type₀
H = λ d → coHom d ℤ/2 Product

private
  target-degree : ∀ r → degree (T.probe r .snd) ≡ 32
  target-degree w9-4-2-1 = refl
  target-degree w10-4-2 = refl
  target-degree w10-5-1 = refl
  target-degree w11-4-1 = refl
  target-degree w11-5 = refl
  target-degree w12-3-1 = refl
  target-degree w12-4 = refl
  target-degree w13-2-1 = refl
  target-degree w13-3 = refl
  target-degree w14-2 = refl
  target-degree w15-1 = refl
  target-degree w16 = refl

  forget-and : ∀ a b → a and b ≡ true → (a ≡ true) × (b ≡ true)
  forget-and false b p = Empty.rec (true≢false (sym p))
  forget-and true b p = refl , p
  nat-equal : ∀ m n → (m ≡ᵇ n) ≡ true → m ≡ n
  nat-equal m n p = ≡ᵇ→≡ (subst Cubical.Data.Bool.Bool→Type (sym p) tt)
  matching : ∀ e d → T.match-exponents e d ≡ true → e ≡ d
  matching (a , b , c) (x , y , z) p = cong₂ _,_ (nat-equal _ _ (outer .fst))
    (cong₂ _,_ (nat-equal _ _ (inner .fst)) (nat-equal _ _ (inner .snd)))
    where
    outer = forget-and (a ≡ᵇ x) ((b ≡ᵇ y) and (c ≡ᵇ z)) p
    inner = forget-and (b ≡ᵇ y) (c ≡ᵇ z) (outer .snd)
  impossible : ∀ b → (b ≡ true → Empty.⊥) → false ≡ b
  impossible false bad = refl
  impossible true bad = Empty.rec (bad refl)
  iso-degree : ∀ {d n} → d ≡ n → AbGroupHom (G d) (G n)
  iso-degree {d} = J (λ n _ → AbGroupHom (G d) (G n)) idGroupHom
  iso-computes : ∀ {d n} (p : d ≡ n) (v : H d) → iso-degree p .fst v ≡ subst H p v
  iso-computes {d} = J (λ n p → (v : H d) → iso-degree p .fst v ≡ subst H p v)
    (λ v → cong (λ f → f .fst v) (transportRefl (idGroupHom {G = Cubical.Algebra.AbGroup.Base.AbGroup→Group (G d)})) ∙ sym (transportRefl v))

module At (r : Index) (coordinate : AbGroupHom (G 32) Scalars)
  (monomial-coefficient : ∀ e (p : degree e ≡ 32) →
    coordinate .fst (subst H p (P.realize (monomial e))) ≡ T.match-exponents e (T.probe r .snd)) where
  private
    ρ : Q.Coordinates
    ρ n with discreteℕ n 32
    ... | yes p = compGroupHom (iso-degree p) coordinate
    ... | no _ = trivGroupHom
    present : ∀ n (eq : n ≡ 32) (v : H n) → ρ n .fst v ≡ coordinate .fst (subst H eq v)
    present n eq v with discreteℕ n 32
    ... | no bad = Empty.rec (bad eq)
    ... | yes p = cong (coordinate .fst) (iso-computes p v ∙ cong (λ q → subst H q v) (isSetℕ n 32 p eq))
    absent : ∀ n → (n ≡ 32 → Empty.⊥) → (v : H n) → ρ n .fst v ≡ false
    absent n bad v with discreteℕ n 32
    ... | no _ = refl
    ... | yes p = Empty.rec (bad p)
    at-32 : ∀ v → coordinate .fst v ≡ ρ 32 .fst v
    at-32 v = sym (present 32 refl v ∙ cong (coordinate .fst) (transportRefl v))
    mono : ∀ e → Dec (degree e ≡ 32) → S.evaluation ρ e ≡ T.match-exponents e (T.probe r .snd)
    mono e (yes p) = present (degree e) p (P.realize (monomial e)) ∙ monomial-coefficient e p
    mono e (no bad) = absent (degree e) bad (P.realize (monomial e))
      ∙ impossible _ (λ yes → bad (cong degree (matching e (T.probe r .snd) yes) ∙ target-degree r))
    monomials : ∀ e → S.evaluation ρ e ≡ T.match-exponents e (T.probe r .snd)
    monomials e = mono e (discreteℕ (degree e) 32)
    action : ∀ n is (v : H n) → ρ (E.output n is) .fst (P.apply n is v) ≡ S.read-word ρ is n .fst v
    action n [] v = refl
    action n (i ∷ is) v = action (n + i) is _
    v = P.realize (input r)
    step : (is : List ℕ) → ρ (E.output 16 is) .fst (P.realize (E.expand is (input r))) ≡ S.read-word ρ is 16 .fst v
    step is = cong (ρ _ .fst) (sym (P.word is (input r))) ∙ action 16 is v
    word : ∀ w → ρ 32 .fst (P.realize (W.polynomial w (input r))) ≡ S.read-word ρ (T.schedule w) 16 .fst v
    word w9-4-2-1 = step (T.schedule w9-4-2-1)
    word w10-4-2 = step (T.schedule w10-4-2)
    word w10-5-1 = step (T.schedule w10-5-1)
    word w11-4-1 = step (T.schedule w11-4-1)
    word w11-5 = step (T.schedule w11-5)
    word w12-3-1 = step (T.schedule w12-3-1)
    word w12-4 = step (T.schedule w12-4)
    word w13-2-1 = step (T.schedule w13-2-1)
    word w13-3 = step (T.schedule w13-3)
    word w14-2 = step (T.schedule w14-2)
    word w15-1 = step (T.schedule w15-1)
    word w16 = step (T.schedule w16)

  module Read = R.Row.Read r coordinate using (observation; expansion)
  open Read using (observation) public
  actual : ∀ w → observation .fst (Actual.Low.value w) ≡ T.entry r w
  actual w = Read.expansion w ∙ at-32 _ ∙ word w
    ∙ Q.cast (S.read-word ρ (T.schedule w)) (R.input-degree r) (P.realize (monomial (T.probe r .fst)))
    ∙ S.word ρ (T.schedule w) (T.probe r .fst)
    ∙ cong (λ f → S.expand (T.schedule w) f (T.probe r .fst)) (funExt monomials)
    ∙ Prune.agrees (T.schedule w) (Prune.schedules w) (T.probe r .fst) (T.probe r .snd)
