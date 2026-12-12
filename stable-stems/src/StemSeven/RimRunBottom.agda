{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunBottom where

-- In the fifth suspension maps out of the four-skeleton read as zero,
-- and everything contributed by the six-skeleton is killed by three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp∙; Susp^'; north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.LowerStableStems using (Fourth; Fifth)
open import StemSeven.PairCollapse using (inc; pair; collapse; module Under)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.NineRunExcision
import StemSeven.MiddleDegree as Degree
import StemSeven.NineRunLift as Lift7


private
  abstract
    fifth-up : Fifth → Null 13 (S₊ 9)
    fifth-up c = contract 13 {A = S₊∙ 9} (isConnectedSubtr 2 8 (sphereConnected 9))
      (λ x → sym (π'-rUnit 13 x) ∙ e x)
      where
      e : Exponent 1 (π'Gr 13 (S₊∙ 9))
      e = up-exp 7 12 1 (2 , refl) {X = S₊∙ 8} (sphereConnected 8)
        (λ x → isContr→isProp c _ _)

Last : Type₀
Last = (p : S₊∙ 8 →∙ S₊∙ 7) (x : π' 14 (S₊∙ 8)) → fst (π'∘∙Hom 13 p) x ≡ 1π' 14

private
  abstract
    finish : Last → (f : S₊ 8 → S₊ 7) (y : S₊ 14 → S₊ 8) →
      T.∥ f ∘ y ≡ (λ _ → ptSn 7) ∥₁
    finish last f y = Tr.rec T.squash₁ (λ p → Tr.rec T.squash₁ (λ q →
      T.map (cong fst) (Iso.fun (ST.PathIdTrunc₀Iso
        {a = (f , p) ∘∙ (y , q)} {b = const∙ (S₊∙ 14) (S₊∙ 7)}) (last (f , p) ST.∣ y , q ∣₂)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 7 (sphereConnected 8)) (y (ptSn 14)) (ptSn 8))))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) (f (ptSn 8)) (ptSn 7)))

module On (e : Enhanced) where
  open Enhanced e
  open Lift7.On e using (X₄; X₆; c₄; c₆)
  module D = Degree.On t r₆ e₆ r₈ e₈
  i = inc a₅ ∘ inc a₄
  j = up 5 i
  A = Susp^' 5 X₄
  B = Susp^' 5 X₆
  private
    u = D.u
    M = P.cofib u
    Q = pair a₄ a₅
    Q' = quotient 5 i Q
    c₅ : isConnectedFun 5 i
    c₅ = isConnectedComp (inc a₅) (inc a₄) 5
      (inrConnected 5 (λ _ → tt) a₅ (isConnected→isConnectedFun 5 (isConnectedSubtr 5 1 (sphereConnected 5))))
      (inrConnected 5 (λ _ → tt) a₄ (isConnected→isConnectedFun 5 (sphereConnected 4)))
    s = inc a₃
    v = up 5 s
    cv : isConnectedFun 9 v
    cv = cf-up 5 4 s (inrConnected 4 (λ _ → tt) a₃ (isConnected→isConnectedFun 4 (sphereConnected 3)))
    R = quotient 5 s (Under.sphere a₃)
    module Low = BM 8 8 14 v (sphereConnected 8) cv (1 , refl)
    module Mid = BM 8 9 14 j (c-up 5 4 c₄) (cf-up 5 5 i c₅) (2 , refl)
    abstract
      cm : isConnected 6 M
      cm = isConnectedCofib 4 (isConnectedFunCancel' u (λ _ → tt) 5
        (isConnected→isConnectedFun 6 (sphereConnected 5))
        (isConnected→isConnectedFun 5 (isConnectedSubtr 5 1 (sphereConnected 5))))

      low-null : Fifth → Last → (f : A → S₊ 7) (y : S₊ 14 → A) →
        T.∥ f ∘ y ≡ (λ _ → ptSn 7) ∥₁
      low-null five last f y = T.rec T.squash₁ (λ { (z , p) →
        T.map (λ q → cong (f ∘_) (sym p) ∙ q) (finish last (f ∘ v) z) })
        (Low.factor R y (fifth-up five _ _))

      relative : Exponent 3 (π'Gr 8 (P.cofib∙ u)) → Exponent 3 (π'Gr 13 (P.cofib∙ j))
      relative k =
        let a₁ = up-exp 4 8 3 (0 , refl) {X = P.cofib∙ u} cm k
            a₂ = up-exp 5 9 3 (1 , refl) {X = Susp∙ M} (c-up 1 6 cm) a₁
            a₃' = up-exp 6 10 3 (2 , refl) {X = Susp∙ (Susp^' 1 M)} (c-up 2 6 cm) a₂
            a₄' = up-exp 7 11 3 (3 , refl) {X = Susp∙ (Susp^' 2 M)} (c-up 3 6 cm) a₃'
            a₅' = up-exp 8 12 3 (4 , refl) {X = Susp∙ (Susp^' 3 M)} (c-up 4 6 cm) a₄'
        in move-exp 13 3 Q' (isConnectedSubtr 2 9 (c-up 5 6 cm)) north a₅' (P.inl tt)

  abstract
    kernel : Fifth → Last → (b : B) (p : Path (P.cofib j) (P.inr b) (P.inl tt)) →
      (f : (B , b) →∙ S₊∙ 7) (x : π' 14 (B , b)) →
      fst (π'∘∙Hom 13 (P.inr , p)) x ≡ 1π' 14 → fst (π'∘∙Hom 13 f) x ≡ 1π' 14
    kernel five last b p f = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _))
      λ y h → T.rec (ST.squash₂ _ _) (λ q →
        T.rec (ST.squash₂ _ _) (λ { (z , w) →
          T.rec (ST.squash₂ _ _) (λ r → cong ST.∣_∣₂ (constantPointed≡ (f ∘∙ y)
            (cong (fst f ∘_) (sym w) ∙ r)))
            (low-null five last (fst f ∘ j) z) })
          (Mid.pull (fst y) (λ x → cong (λ g → fst g x) q)))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = (P.inr , p) ∘∙ y} {b = const∙ _ _}) h)

    three : Exponent 3 (π'Gr 8 (P.cofib∙ u)) → Fifth → Last → (b : B) →
      (f : (B , b) →∙ S₊∙ 7) (x : π' 14 (B , b)) →
      pos 3 ℤ[ π'Gr 13 (S₊∙ 7) ]· fst (π'∘∙Hom 13 f) x ≡ 1π' 14
    three low five last b f x = sym (homPresℤ· (π'∘∙Hom 13 f) x (pos 3))
      ∙ Tr.rec (ST.squash₂ _ _) (λ p →
        let q = π'∘∙Hom {A = B , b} {B = P.cofib∙ j} 13 (P.inr , p)
        in kernel five last b p f _ (homPresℤ· q x (pos 3) ∙ relative low _))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 9 (isConnectedCofib 9 (cf-up 5 5 i c₅)))
          (P.inr b) (P.inl tt)))
