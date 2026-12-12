{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunBottom where

-- In the fifth suspension the four-skeleton contributes nothing,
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
import StemSeven.NineRunMoore as Moore

private
  abstract
    fourth-up : Fourth → Null 12 (S₊ 9)
    fourth-up c = contract 12 {A = S₊∙ 9} (isConnectedSubtr 2 8 (sphereConnected 9))
      (λ x → sym (π'-rUnit 12 x) ∙ e₂ x)
      where
      e₁ : Exponent 1 (π'Gr 11 (S₊∙ 8))
      e₁ = up-exp 6 10 1 (2 , refl) {X = S₊∙ 7} (sphereConnected 7)
        (λ x → isContr→isProp c _ _)
      e₂ : Exponent 1 (π'Gr 12 (S₊∙ 9))
      e₂ = up-exp 7 11 1 (3 , refl) {X = S₊∙ 8} (sphereConnected 8) e₁

    fifth-null : Fifth → Null 12 (S₊ 8)
    fifth-null c = contract 12 {A = S₊∙ 8} (isConnectedSubtr 2 7 (sphereConnected 8))
      (λ x → isContr→isProp c _ _)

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
    module Low = BM 8 8 13 v (sphereConnected 8) cv (2 , refl)
    module Mid = BM 8 9 13 j (c-up 5 4 c₄) (cf-up 5 5 i c₅) (3 , refl)
    module Start = BM 3 4 6 i c₄ c₅ (0 , refl)

    abstract
      cm : isConnected 6 M
      cm = isConnectedCofib 4 (isConnectedFunCancel' u (λ _ → tt) 5
        (isConnected→isConnectedFun 6 (sphereConnected 5))
        (isConnected→isConnectedFun 5 (isConnectedSubtr 5 1 (sphereConnected 5))))

      low-null : Fourth → Fifth → Null 12 A
      low-null four five y b = T.rec T.squash₁ (λ { (z , p) →
        Tr.rec T.squash₁ (λ r → T.map
          (λ q → sym p ∙ cong (v ∘_) q ∙ funExt (λ _ → r)) (fifth-null five z (ptSn 8)))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 7 (c-up 5 4 c₄)) (v (ptSn 8)) b)) })
        (Low.factor R y (fourth-up four _ _))

      relative : Exponent 3 (π'Gr 12 (P.cofib∙ j))
      relative x = T.rec (ST.squash₂ _ _) (λ { (p , d) →
        let k = Moore.On.eight (u , p) d
            a₁ = up-exp 4 7 3 (1 , refl) {X = P.cofib∙ u} cm k
            a₂ = up-exp 5 8 3 (2 , refl) {X = Susp∙ M} (c-up 1 6 cm) a₁
            a₃' = up-exp 6 9 3 (3 , refl) {X = Susp∙ (Susp^' 1 M)} (c-up 2 6 cm) a₂
            a₄' = up-exp 7 10 3 (4 , refl) {X = Susp∙ (Susp^' 2 M)} (c-up 3 6 cm) a₃'
            a₅' = up-exp 8 11 3 (5 , refl) {X = Susp∙ (Susp^' 3 M)} (c-up 4 6 cm) a₄'
        in move-exp 12 3 Q' (isConnectedSubtr 2 9 (c-up 5 6 cm)) north a₅' (P.inl tt) x })
        D.degree₃

  abstract
    lift-six : (y : S₊ 6 → X₆) → Through 6 i y
    lift-six y = Start.factor Q y (T.rec T.squash₁ (λ { (p , d) →
      contract 5 {A = P.cofib∙ u} (isConnectedSubtr 2 4 cm) (Moore.On.six (u , p) d) _ _ }) D.degree₃)

    kernel : Fourth → Fifth → (b : B) (p : Path (P.cofib j) (P.inr b) (P.inl tt)) →
      (x : π' 13 (B , b)) → fst (π'∘∙Hom 12 (P.inr , p)) x ≡ 1π' 13 → x ≡ 1π' 13
    kernel four five b p = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _))
      λ y h → T.rec (ST.squash₂ _ _) (λ q →
        T.rec (ST.squash₂ _ _) (λ { (z , w) →
          T.rec (ST.squash₂ _ _) (λ r → cong ST.∣_∣₂ (constantPointed≡ y
            (sym w ∙ cong (j ∘_) r ∙ funExt λ _ → funExt⁻ w (ptSn 13) ∙ snd y)))
            (low-null four five z (z (ptSn 13))) })
          (Mid.pull (fst y) (λ x → cong (λ f → fst f x) q)))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = (P.inr , p) ∘∙ y} {b = const∙ _ _}) h)

    three : Fourth → Fifth → (b : B) → Exponent 3 (π'Gr 12 (B , b))
    three four five b x = Tr.rec (ST.squash₂ _ _) (λ p →
      let q = π'∘∙Hom {A = B , b} {B = P.cofib∙ j} 12 (P.inr , p)
      in kernel four five b p _ (homPresℤ· q x (pos 3) ∙ relative _))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 9 (isConnectedCofib 9 (cf-up 5 5 i c₅)))
        (P.inr b) (P.inl tt)))

