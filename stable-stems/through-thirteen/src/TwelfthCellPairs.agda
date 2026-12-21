{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthCellPairs where

-- The two relevant degrees of the fivefold suspended circle filtration.
-- In dimension 15 we need an exponent. In dimension 19 we need only
-- vanishing after reading into S⁷.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Nat using (ℕ; _+_; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; Susp∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; move-exp)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.PairCollapse using (inc; pair; collapse; module Under)
open import StemThree.TwoPrimaryReadout using (multiply)
open import TwelfthCellTest using (Clear; Cancel; move; carry; module Exceptional)
import LongMoorePairs as Old
import FibreConeExcision

S : Type₀ → Pointed₀
S A = Susp∙ (Susp^' 4 A)

module Step {A B : Type₀} (f : A → B) (c : isConnected 5 A)
    (cf : isConnectedFun 7 f) (Y : Pointed₀) (cy : isConnected 2 (typ Y))
    (eq : P.cofib (up 5 f) ≃ typ Y) where
  i : S A →∙ S B
  i = up 5 f , refl
  conn = cf-up 5 7 f cf
  module E = FibreConeExcision.Attachment 18 9 11 refl (c-up 5 5 c) i conn
  module F = FibreConeExcision.Attachment 14 9 7 refl (c-up 5 5 c) i (isConnectedFunSubtr 8 4 _ conn)
  H = π'Gr 14 (S B)
  push = π'∘∙Hom 14 i

  abstract
    exponent : (d k : ℕ) → Exponent d (π'Gr 14 (S A)) → Exponent k (π'Gr 14 Y) → Exponent (d · k) H
    exponent d k lo hi x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      multiply H x d k ∙ cong (pos d ℤ[ H ]·_) (sym t) ∙ sym (homPresℤ· push v (pos d))
      ∙ cong (fst push) (lo v) ∙ IsGroupHom.pres1 (snd push) })
      (F.kernel _ (homPresℤ· (π'∘∙Hom 14 F.j) x (pos k) ∙ move-exp 14 k eq cy (pt Y) hi (pt F.Y) _))

    clear : Cancel → (k : ℕ) → Clear (S A) → Exponent (2 ^ k) (π'Gr 18 Y) → Clear (S B)
    clear cancel k lo hi = carry cancel i k lo λ x → E.kernel _
      (homPresℤ· (π'∘∙Hom 18 E.j) x (pos (2 ^ k)) ∙ move-exp 18 (2 ^ k) eq cy (pt Y) hi (pt E.Y) _)

module Pair (n : ℕ) {A : Type₀} (a : S₊ (6 + n) → A) (b : S₊ (7 + n) → P.cofib a)
  (c : isConnected 5 A) where
  module L = Old.Pair n a b c
  open L public using (g; B; next)
  Y = P.cofib∙ (up 5 g)
  open Step L.f c L.connected Y (isConnectedSubtr 2 3 (Old.bottom (7 + n) (up 5 g)))
    (compEquiv (quotient 5 L.f (pair a b)) (invEquiv (quotient 5 g (idEquiv _)))) public
    using (exponent; clear)

module Special {A : Type₀} (a : S₊ 10 → A) (b : S₊ 11 → P.cofib a)
    (c : isConnected 5 A) where
  module D = Exceptional {S A} (c-up 5 5 c) (up 5 a , refl)
  incl = inc b
  next : isConnected 5 (P.cofib a)
  next = isConnectedFun→isConnected 5 (isConnectedFunCancel (inc a) (λ _ → tt) 4
    (inrConnected 4 (λ _ → tt) a (isConnected→isConnectedFun 4
      (isConnectedSubtr 4 7 (sphereConnected 10)))) (isConnected→isConnectedFun 5 c))

  module E = Step incl next (inrConnected 7 (λ _ → tt) b
    (isConnected→isConnectedFun 7 (isConnectedSubtr 7 5 (sphereConnected 11))))
    (S₊∙ 17) (isConnectedSubtr 2 16 (sphereConnected 17)) (quotient 5 incl (Under.sphere b))

  abstract
    clear : Cancel → Exponent 16 (π'Gr 14 (S A)) → Clear (S A) → Clear (S₊∙ 16) →
      Exponent 2 (π'Gr 18 (S₊∙ 17)) → Clear (S (P.cofib b))
    clear cancel low lo hi two = E.clear cancel 1
      (move {X = S (P.cofib a)} {Y = P.cofib∙ (up 5 a)}
        (invEquiv (quotient 5 a (idEquiv _)))
        (isConnectedSubtr 2 6 (D.A.next low)) (D.clear low cancel lo hi)) two
