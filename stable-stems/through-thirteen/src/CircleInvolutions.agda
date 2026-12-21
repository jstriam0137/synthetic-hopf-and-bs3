{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleInvolutions where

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

-- The complete stable image from S³ has bound 4608. Its multiples
-- by nine, and hence its part killed by two, have bound 512.
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import CircleLayer using (first)
open import ScaledExcision using (Size; trivial; module Pair)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model; stages)
open import StemSeven.TorsionTransfer using (inverse)
import CircleSixPair
import CirclePairBounds as B
import CircleAssembly
import CircleOddFactors as Odd
import CircleStableImage as S
import EnhancedDegrees as D
open import NuConeExact using (bottom; Cone)
open import ThirteenJames using (Stable)

module On (s : Model) where
  open Model s using (earlier; a₁₅)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
  open Enhanced e using (a₃; a₄; a₅; a₆; a₇; a₈; a₉; a₁₀)
  open CircleAssembly.On s using (module A₃; module A₄; module A₅; module A₆; module A₇; module A₈; module M; two)
  module P₃ = Pair 0 a₄ a₅ (first a₃)
  module P₄ = Pair 2 a₆ a₇ A₃.next
  module P₅ = Pair 4 a₈ a₉ A₄.next
  module P₆ = Pair 6 a₁₀ a₁₁ A₅.next
  module P₇ = Pair 8 a₁₂ a₁₃ A₆.next
  module P₈ = Pair 10 a₁₄ a₁₅ A₇.next
  module R = S.On.R s
  K = π'Gr 27 (CircleLayer.S A₈.B)

  abstract
    three : Size 3 2 A₃.B
    three = P₃.carry 1 3 2 1 (trivial (π'Gr 27 (CircleLayer.S (P.cofib a₃))) two)
      (Odd.Three.count A₃.g M.degree₃)

    four : Size 3 32 A₄.B
    four = P₄.carry 3 1 2 16 three (trivial (π'Gr 27 A₄.Y) (B.Four.bound A₄.g M.degree₄))

    five : Size 3 32 A₅.B
    five = P₅.carry 3 1 32 1 four (trivial (π'Gr 27 A₅.Y) (B.Five.bound A₅.g (D.On.five e)))

    six : Size 9 64 A₆.B
    six = P₆.carry 3 3 32 2 five (Odd.Six.count A₆.g (CircleSixPair.On.pointed earlier))

    seven : Size 9 64 A₇.B
    seven = P₇.carry 9 1 64 1 six (trivial (π'Gr 27 A₇.Y) (B.Seven.bound A₇.g (Long.pointed earlier)))

    eight : Size 9 512 A₈.B
    eight = P₈.carry 9 1 64 8 seven (trivial (π'Gr 27 A₈.Y) (B.Eight.bound A₈.g (Model.pointed s)))

    image : ImageBound 512 ((pos 9 ℤ[ Stable ]·_) ∘ fst S.E)
    image = image-via _ (fst R.send ∘ (pos 9 ℤ[ K ]·_))
      (λ x → T.map (λ { (v , t) → v , homPresℤ· R.send v (pos 9)
        ∙ cong (pos 9 ℤ[ Stable ]·_) t }) (R.factors x))
      (image-postcompose (pos 9 ℤ[ K ]·_) (fst R.send) eight)

abstract
  image : ImageBound 512 ((pos 9 ℤ[ Stable ]·_) ∘ fst S.E)
  image = T.rec (isPropImageBound 512 ((pos 9 ℤ[ Stable ]·_) ∘ fst S.E)) On.image stages

module After {H : Group₀} (f : GroupHom Stable H) where
  h = compGroupHom S.E f
  P : fst H → Type₀
  P x = (pos 2 ℤ[ H ]· x ≡ GroupStr.1g (snd H)) × isInIm h x
  X = Σ (fst H) P
  abstract
    bound : Bound 512 X
    bound l u = T.map (λ { (lab , p) → lab , λ i j e → Σ≡Prop
      (λ _ → isProp× (GroupStr.is-set (snd H) _ _) T.squash₁) (p i j e) }) (small l u)
      where
      small : ImageBound 512 (fst {B = P})
      small = image-via _ (fst f ∘ (pos 9 ℤ[ Stable ]·_) ∘ fst S.E)
        (λ { (x , t , m) → T.map (λ { (v , e) → v , homPresℤ· f (fst S.E v) (pos 9)
          ∙ cong (pos 9 ℤ[ H ]·_) e ∙ sym (GroupStr.·IdR (snd H) _)
          ∙ snd (inverse 2 9 1 4 refl) H x t }) m })
        (image-postcompose ((pos 9 ℤ[ Stable ]·_) ∘ fst S.E) (fst f) image)

module StableImage = After (idGroupHom {G = Stable})
module ConeImage = After bottom
