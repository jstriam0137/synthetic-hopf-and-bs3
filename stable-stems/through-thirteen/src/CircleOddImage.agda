{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleOddImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- On 256-multiples only the third and sixth pairs are visible.
-- Each contributes at most three values. Killing both gives the
-- integral period without assuming a finite presentation.
open import Cubical.Foundations.Equiv using (invEquiv; idEquiv)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Fin.Properties using (isPropFin1)
open import CircleLayer using (first; S)
open import ScaledExcision using (Size; Small; trivial; move)
open import StemSeven.NineRunExcision using (up; quotient)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model; stages)
import CircleSixPair
import CirclePairBounds as B
import CircleAssembly
import CircleOddFactors as Odd
import CircleEvenFactors as Even
import CircleStableImage as Source
import CircleInvolutions as Binary
import LongMoorePairs as Old
import EnhancedDegrees as D
open import NuConeExact using (bottom; Cone)
open import ThirteenJames using (Stable)

module On (s : Model) where
  open Model s using (earlier)
  open Long earlier using (e)
  open Enhanced e using (a₃)
  open CircleAssembly.On s using (module A₃; module A₄; module A₅; module A₆; module A₇; module A₈; module M)
  open Binary.On s using (module P₃; module P₄; module P₅; module P₆; module P₇; module P₈; module R; K)

  abstract
    base : Size 2 1 (P.cofib a₃)
    base = move (P.cofib∙ (up 13 a₃)) (invEquiv (quotient 13 a₃ (idEquiv _)))
      (isConnectedSubtr 2 3 (Old.bottom 11 (up 13 a₃))) (Even.two a₃ (Initial.On.pointed e)) (pt (S (P.cofib a₃)))
      where
      import StemSeven.InitialDegree as Initial

  module At (m n a b : ℕ) (lo : Small m a (π'Gr 27 A₃.Y)) (hi : Small n b (π'Gr 27 A₆.Y)) where
    d₃ = 2 · m
    d₄ = d₃ · 8
    d₅ = d₄ · 1
    d₆ = d₅ · n
    d₇ = d₆ · 1
    d₈ = d₇ · 8
    k₃ = a · 1
    k₄ = 1 · k₃
    k₅ = 1 · k₄
    k₆ = b · k₅
    k₇ = 1 · k₆
    k₈ = 1 · k₇

    abstract
      three : Size d₃ k₃ A₃.B
      three = P₃.carry 2 m 1 a base lo

      four : Size d₄ k₄ A₄.B
      four = P₄.carry d₃ 8 k₃ 1 three (Even.four A₄.g M.degree₄)

      five : Size d₅ k₅ A₅.B
      five = P₅.carry d₄ 1 k₄ 1 four (trivial (π'Gr 27 A₅.Y) (B.Five.bound A₅.g (D.On.five e)))

      six : Size d₆ k₆ A₆.B
      six = P₆.carry d₅ n k₅ b five hi

      seven : Size d₇ k₇ A₇.B
      seven = P₇.carry d₆ 1 k₆ 1 six (trivial (π'Gr 27 A₇.Y) (B.Seven.bound A₇.g (Long.pointed earlier)))

      eight : Size d₈ k₈ A₈.B
      eight = P₈.carry d₇ 8 k₇ 1 seven (Even.eight A₈.g (Model.pointed s))

      image : ImageBound k₈ ((pos d₈ ℤ[ Stable ]·_) ∘ fst Source.E)
      image = image-via _ (fst R.send ∘ (pos d₈ ℤ[ K ]·_))
        (λ x → T.map (λ { (v , t) → v , homPresℤ· R.send v (pos d₈)
          ∙ cong (pos d₈ ℤ[ Stable ]·_) t }) (R.factors x))
        (image-postcompose (pos d₈ ℤ[ K ]·_) (fst R.send) eight)

  module Nine = At 1 2 3 3 (trivial (π'Gr 27 A₃.Y) (B.Three.bound A₃.g M.degree₃))
    (Even.Six.count A₆.g (CircleSixPair.On.pointed earlier))
  module One = At 3 6 1 1 (Odd.Three.count A₃.g M.degree₃)
    (Even.six A₆.g (CircleSixPair.On.pointed earlier))

module _ {A G : Group₀} (f : GroupHom A G) (d : ℕ) where
  abstract
    period : ImageBound 1 ((pos d ℤ[ G ]·_) ∘ fst f) →
      (x : fst A) → pos d ℤ[ G ]· fst f x ≡ GroupStr.1g (snd G)
    period small x = T.rec (GroupStr.is-set (snd G) _ _)
      (λ { (l , p) → p fzero fone (isPropFin1 _ _)
        ∙ cong (pos d ℤ[ G ]·_) (pres1 (snd f)) ∙ rUnitℤ· G (pos d) }) (small 2 z)
      where
      z : Fin 2 → fst A
      z (0 , _) = x
      z (1 , _) = GroupStr.1g (snd A)
      z (suc (suc _) , ())

abstract
  image : ImageBound 9 ((pos 256 ℤ[ Stable ]·_) ∘ fst Source.E)
  image = T.rec (isPropImageBound 9 ((pos 256 ℤ[ Stable ]·_) ∘ fst Source.E)) On.Nine.image stages

  exponent : (x : fst Source.G) → pos 2304 ℤ[ Stable ]· fst Source.E x ≡ 1π' 28
  exponent = period Source.E 2304 (T.rec (isPropImageBound 1 ((pos 2304 ℤ[ Stable ]·_) ∘ fst Source.E)) On.One.image stages)
