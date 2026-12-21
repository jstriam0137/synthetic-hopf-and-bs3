{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CirclePostImage where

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

-- Project the circle filtration to the stable group before estimating
-- image sizes. This removes the first binary direction completely.
open import CircleLayer using (first)
open import CirclePostExcision using (Size; module Pair) renaming (first to start)
open import ScaledExcision using (Small; trivial)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model; stages)
open import ThirteenJames using (Stable)
import CircleStableImage as Source
import CircleAssembly
import CircleLayer
import StemSeven.InitialDegree as Initial
import EnhancedDegrees as D
import CircleSixPair
import CirclePairBounds as B
import CircleOddFactors as Odd
import CircleEvenFactors as Even
import CircleOddImage

module On (s : Model) where
  open Model s using (earlier)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
  open Enhanced e using (a₃; a₄; a₅; a₆; a₇; a₈; a₉; a₁₀)
  open CircleAssembly.On s using (module A₃; module A₄; module A₅; module A₆; module A₇; module A₈; module M)
  module P₃ = Pair 0 a₄ a₅ (first a₃)
  module P₄ = Pair 2 a₆ a₇ A₃.next
  module P₅ = Pair 4 a₈ a₉ A₄.next
  module P₆ = Pair 6 a₁₀ a₁₁ A₅.next
  module P₇ = Pair 8 a₁₂ a₁₃ A₆.next
  module P₈ = Pair 10 a₁₄ (Model.a₁₅ s) A₇.next
  module R = Source.On.R s
  K = π'Gr 27 (CircleLayer.S A₈.B)

  abstract
    base : Size 1 1 (P.cofib a₃)
    base = start a₃ (Initial.On.pointed e)

  module At (m n p a b c : ℕ)
    (lo : Small m a (π'Gr 27 A₃.Y)) (mid : Small n b (π'Gr 27 A₄.Y))
    (hi : Small p c (π'Gr 27 A₆.Y)) where
    d = (m · n) · p
    k = c · (b · a)
    abstract
      three : Size m a A₃.B
      three = subst2 (λ d k → Size d k A₃.B) (Cubical.Data.Nat.·-identityˡ m) (·-identityʳ a)
        (P₃.carry 1 m 1 a base lo)

      four : Size (m · n) (b · a) A₄.B
      four = P₄.carry m n a b three mid

      five : Size (m · n) (b · a) A₅.B
      five = subst2 (λ d k → Size d k A₅.B) (·-identityʳ (m · n)) (Cubical.Data.Nat.·-identityˡ (b · a))
        (P₅.carry (m · n) 1 (b · a) 1 four (trivial (π'Gr 27 A₅.Y) (B.Five.bound A₅.g (D.On.five e))))

      six : Size d k A₆.B
      six = P₆.carry (m · n) p (b · a) c five hi

      seven : Size d k A₇.B
      seven = subst2 (λ d k → Size d k A₇.B) (·-identityʳ d) (Cubical.Data.Nat.·-identityˡ k)
        (P₇.carry d 1 k 1 six (trivial (π'Gr 27 A₇.Y) (B.Seven.bound A₇.g (Long.pointed earlier))))

    abstract
      image : (e h : ℕ) → Small e h (π'Gr 27 A₈.Y) →
        ImageBound (h · k) ((pos (d · e) ℤ[ Stable ]·_) ∘ fst Source.E)
      image e h last = let t = pos (d · e) in
        image-via _ (fst R.send ∘ (t ℤ[ K ]·_))
          (λ x → T.map (λ { (v , q) → v , homPresℤ· R.send v t
            ∙ cong (t ℤ[ Stable ]·_) q }) (R.factors x))
          (P₈.carry d e k h seven last R.f)

  module Binary = At 3 1 3 1 16 2
    (Odd.Three.count A₃.g M.degree₃)
    (trivial (π'Gr 27 A₄.Y) (B.Four.bound A₄.g M.degree₄))
    (Odd.Six.count A₆.g (CircleSixPair.On.pointed earlier))

  module Full = At 1 1 1 3 16 6
    (trivial (π'Gr 27 A₃.Y) (B.Three.bound A₃.g M.degree₃))
    (trivial (π'Gr 27 A₄.Y) (B.Four.bound A₄.g M.degree₄))
    (trivial (π'Gr 27 A₆.Y) (B.Six.bound A₆.g (CircleSixPair.On.pointed earlier)))

  module Period = At 3 8 6 1 1 1
    (Odd.Three.count A₃.g M.degree₃)
    (Even.four A₄.g M.degree₄)
    (Even.six A₆.g (CircleSixPair.On.pointed earlier))

  abstract
    all : ImageBound 2304 (fst Source.E)
    all = image-via _ ((pos 1 ℤ[ Stable ]·_) ∘ fst Source.E)
      (λ x → T.∣ x , GroupStr.·IdR (snd Stable) _ ∣₁)
      (Full.image 1 8 (trivial (π'Gr 27 A₈.Y) (B.Eight.bound A₈.g (Model.pointed s))))

    binary : ImageBound 256 ((pos 9 ℤ[ Stable ]·_) ∘ fst Source.E)
    binary = Binary.image 1 8 (trivial (π'Gr 27 A₈.Y) (B.Eight.bound A₈.g (Model.pointed s)))

    period : ImageBound 1 ((pos 1152 ℤ[ Stable ]·_) ∘ fst Source.E)
    period = Period.image 8 1 (Even.eight A₈.g (Model.pointed s))

abstract
  image : ImageBound 2304 (fst Source.E)
  image = T.rec (isPropImageBound _ _) On.all stages

  binary : ImageBound 256 ((pos 9 ℤ[ Stable ]·_) ∘ fst Source.E)
  binary = T.rec (isPropImageBound _ _) On.binary stages

  exponent : (x : fst Source.G) → pos 1152 ℤ[ Stable ]· fst Source.E x ≡ 1π' 28
  exponent = CircleOddImage.period Source.E 1152 (T.rec (isPropImageBound _ _) On.period stages)
