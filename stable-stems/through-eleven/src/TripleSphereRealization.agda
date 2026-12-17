{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleSphereRealization where

private
  module TripleSphereTransfer where
    private
      module TripleSphereBottom where
        open import Cubical.Foundations.Prelude
        open import Cubical.Data.Int.Base using (pos)
        open import Cubical.HITs.Sn using (sphereConnected)
        import Cubical.HITs.SetTruncation as ST
        import Cubical.HITs.PropositionalTruncation as T
        open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
        open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
        open import HopfStable.Connectivity using (connected-pi'-contractible)
        open import TripleSphereFibre using (module F; Period)
        open import TripleSphereExact using (S; Scale)

        abstract
          bottom : Scale 10 → Period 3 9 F.fib
          bottom scale x = T.rec (ST.squash₂ _ _) (λ { (v , e) →
              cong (pos 3 ℤ[ π'Gr 9 F.fib ]·_) (sym e)
              ∙ sym (homPresℤ· (F.B→fib 9) v (pos 3))
              ∙ F.Im-A→B⊂Ker-B→fib 9 _ T.∣ v , scale v ∣₁ })
            (F.Ker-fib→A⊂Im-B→fib 9 x (isContr→isProp trivial _ _))
            where
            trivial : isContr (π' 10 S)
            trivial = connected-pi'-contractible {A = S} 9 (sphereConnected 11)

    -- The fibre is five- and four-fold looped to serve as a target for
    -- the bottom and next stages of the relative James comparison.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Int.Properties using (·Comm; ·suc→0)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
    open import TripleSphereFibre using (X; Y; Period; module F)
    open import TripleSphereExact using (S; G; up; trivial; injective; nine; Scale)
    open TripleSphereBottom using (bottom)
    open import Cubical.Homotopy.Group.Base using (π'; 1π')
    open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)

    module At (degree : GroupEquiv (G 10) ℤGroup)
      (one : Period 2 11 S) (two : Period 2 12 S)
      (four : Period 2 14 S) (five : Period 2 15 S) (six : Period 2 16 S)
      (s₀ : Scale 10) (s₁ : Scale 11) (s₂ : Scale 12) (s₃ : Scale 13)
      (s₄ : Scale 14) (s₅ : Scale 15) (s₆ : Scale 16) (s₇ : Scale 17) where
      open IsGroupHom
      private
        integer = GroupEquiv→GroupHom degree
        e = fst degree
        abstract
          base : isInjective (F.A→B 10)
          base x p = sym (retEq e x) ∙ cong (invEq e)
            (·suc→0 (fst e x) 2 (·Comm _ _ ∙ ℤ·≡· (pos 3) _
              ∙ sym (homPresℤ· integer x (pos 3)) ∙ cong (fst e) (sym (s₀ x) ∙ p)
              ∙ pres1 (snd integer)) ∙ sym (pres1 (snd integer))) ∙ retEq e _

      abstract
        Y₄ : Period 3 4 Y
        Y₄ = up 3 5 4 (bottom s₀)

        Y₁₁ : Period 9 11 Y
        Y₁₁ = up 9 5 11 (nine 16 s₆ s₇)

        Y₅ : Period 1 5 Y
        Y₅ = up 1 5 5 (trivial 10 base s₁ one)

        Y₆ : Period 1 6 Y
        Y₆ = up 1 5 6 (trivial 11 (injective 11 s₁ one) s₂ two)

        Y₈ : Period 9 8 Y
        Y₈ = up 9 5 8 (nine 13 s₃ s₄)

        Y₉ : Period 1 9 Y
        Y₉ = up 1 5 9 (trivial 14 (injective 14 s₄ four) s₅ five)

        Y₁₀ : Period 1 10 Y
        Y₁₀ = up 1 5 10 (trivial 15 (injective 15 s₅ five) s₆ six)

        X₈ : Period 9 8 X
        X₈ = up 9 4 8 (nine 12 s₂ s₃)

        X₁₂ : Period 9 12 X
        X₁₂ = up 9 4 12 (nine 16 s₆ s₇)

-- The fibre is five- and four-fold looped to serve as a target for
-- the bottom and next stages of the relative James comparison.
open import Cubical.Foundations.Prelude
open import StableStems.ClassicalLow using (first; degree)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableStems.SixthRange using (module At)
open import SecondStem using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import TripleSphereFibre using (X; Y; Period; module F)
open import TripleSphereAction using (post)
open import TripleSphereExact using (S; G; up; trivial; injective; nine)
private module D = TripleSphereTransfer

private
  abstract
    one : Period 2 11 S
    one = Chart.period 1 (G 11) (first 8)

    two : Period 2 12 S
    two = Chart.period 1 (G 12) (second-stem 7)

    four : Period 2 14 S
    four x = isContr→isProp (fourth-stem 5) _ _

    five : Period 2 15 S
    five x = isContr→isProp (fifth-stem 4) _ _

open D.At (degree 9) one two four five (At.exponent-two 3)
  (post 0 9) (post 1 8) (post 2 7) (post 3 6) (post 4 5)
  (post 5 4) (post 6 3) (post 7 2) public
