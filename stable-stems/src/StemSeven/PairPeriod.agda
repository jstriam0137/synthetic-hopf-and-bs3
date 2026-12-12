{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PairPeriod where

-- Multiplication by six sends every degree-nine class to the
-- four-skeleton after three suspensions. This gives a conditional
-- exponent on E(π₁₀(S³)) without spending a factor of four.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.SphereAction using (module Read)
open import StemSeven.TripleRead using (E; Values; read; factor)
open import StemSeven.PeriodCarry using (Everywhere)
open import StemSeven.FromThree using (S)
open import StemSeven.PairCollapse using (inc)
open import StemSeven.EnhancedChain using (Enhanced; stages)
open import StemSeven.BinaryPeriod using (NineFive; module Using)
open import StemSeven.LowerStableStems using (Fourth; Fifth; Sixth)
import StemSeven.LowerReadZero as Z
import StemSeven.PairQuotient as Q
import StemSeven.JamesEight as J

Thirty : Type₀
Thirty = (x : fst S) → pos 30 ℤ[ π'Gr 15 (S₊∙ 9) ]· fst E x ≡ 1π' 16

module For (e : Enhanced) where
  open Enhanced e
  open J.For t
  open Q.Q a₄ a₅ a₆ a₇ a₈ a₉
  f = inc a₅ ∘ inc a₄
  g = inc a₇ ∘ inc a₆
  h = g ∘ f
  private
    ca : isConnected 4 (P.cofib a₃)
    ca = isConnectedCofib 2 (isConnectedFunCancel' a₃ (λ _ → tt) 3
      (isConnected→isConnectedFun 4 (sphereConnected 3))
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 1 (sphereConnected 3))))
    cell : {A B : Type₀} (u : A → B) → isConnected 5 A → isConnectedFun 5 (inc u)
    cell u c = inrConnected 5 (λ _ → tt) u (isConnected→isConnectedFun 5 c)
    ch : isConnectedFun 5 h
    ch = isConnectedComp g f 5
      (isConnectedComp (inc a₇) (inc a₆) 5
        (cell a₇ (isConnectedSubtr 5 3 (sphereConnected 7)))
        (cell a₆ (isConnectedSubtr 5 2 (sphereConnected 6))))
      (isConnectedComp (inc a₅) (inc a₄) 5
        (cell a₅ (isConnectedSubtr 5 1 (sphereConnected 5))) (cell a₄ (sphereConnected 4)))
    step : typ Y6 → P.cofib h
    step (P.inl _) = P.inl tt
    step (P.inr x) = P.inr (g x)
    step (P.push a i) = P.push a i
    back : typ Y8 → P.cofib h
    back (P.inl z) = step z
    back (P.inr x) = P.inr x
    back (P.push y i) = P.inr (g y)

    module At (b : X₈) (four : Fourth) (five : Fifth) (six : Sixth) where
      X : Pointed₀
      X = X₈ , b
      R : Pointed₀
      R = typ Y8 , q8 b
      q : X →∙ R
      q = q8 , refl
      pr = π'∘∙Hom 8 q
      module M = Read.Along 8 X read₈
      abstract
        zero : (x : π' 9 X) → isInKer pr x → isInKer E (fst M.read x)
        zero = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ y p →
          T.rec (ST.squash₂ _ _) (λ u → T.rec (ST.squash₂ _ _) (λ { (w , a) →
            sym (cong (fst E) (M.natural y)) ∙ sym a
              ∙ Z.Using.zero four five six a₃ (read₈ ∘ h) w })
            (factor h ca ch read₈ (fst y) (P.inr b) (λ x → cong (λ v → back (fst v x)) u)))
            (Iso.fun (ST.PathIdTrunc₀Iso {a = q ∘∙ y} {b = const∙ _ _}) p)

        kill : Everywhere 6 (typ Y8) → (x : π' 9 X) →
          pos 6 ℤ[ π'Gr 15 (S₊∙ 9) ]· fst E (fst M.read x) ≡ 1π' 16
        kill small x = sym (homPresℤ· E _ (pos 6)) ∙ cong (fst E) (sym (homPresℤ· M.read x (pos 6)))
          ∙ zero _ (homPresℤ· pr x (pos 6) ∙ small (q8 b) (fst pr x))

  abstract
    period : NineFive → Fourth → Fifth → Sixth → Thirty
    period low four five six x = multiply _ (fst E x) 6 5 ∙ cong (pos 6 ℤ[ π'Gr 15 (S₊∙ 9) ]·_)
      (sym (homPresℤ· E x (pos 5))) ∙ T.rec (ST.squash₂ _ _) (λ { (y , p) →
        let module A = At (y (ptSn 9)) four five six
        in cong (λ v → pos 6 ℤ[ π'Gr 15 (S₊∙ 9) ]· fst E v) (sym p ∙ A.M.natural (y , refl))
          ∙ A.kill (Using.relative e low) ST.∣ y , refl ∣₂ }) (times-five x)

abstract
  period : NineFive → Fourth → Fifth → Sixth → Thirty
  period low four five six x = T.rec (ST.squash₂ _ _)
    (λ e → For.period e low four five six x) stages
