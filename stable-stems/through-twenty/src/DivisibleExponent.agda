{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DivisibleExponent where

-- A finitely generated abelian group on which multiplication by
-- d ≥ 2 is onto has a positive exponent. If a is the integral
-- inverse scalar on this group, then |da−1| is such an exponent.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-suc)
open import Cubical.Data.Int.Base using (pos; negsuc)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·; ℤ·-negsuc)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RelativeMultiple using (Divisible; Killed)
open import GeneratedFrames using (Generated)
import FiniteDivision

module At (V : AbGroup ℓ-zero) (n : ℕ) where
  d = 2 + n
  G = AbGroup→Group V
  Bound = Σ[ k ∈ ℕ ] Killed (suc k) G
  private
    module A = AbGroupStr (snd V)
    module P = GroupTheory G
    module F = FiniteDivision.For V (pos d)

    scalar : F.ScalarOn {W = V} idGroupHom → Bound
    scalar (pos zero , e) = 0 , λ x → A.+IdR _ ∙ sym (e x) ∙ rUnitℤ· G (pos d)
    scalar (pos (suc a) , e) = a + (a + n · suc a) , λ x → P.1gUniqueR x
      (cong (λ k → pos (suc k) ℤ[ G ]· x) (sym (+-suc a (a + n · suc a)))
        ∙ multiply G x d (suc a) ∙ e x)
    scalar (negsuc a , e) = d · suc a , λ x →
      cong (A._+ (pos (d · suc a) ℤ[ G ]· x))
        (sym (e x) ∙ cong (pos d ℤ[ G ]·_) (ℤ·-negsuc G a x)
          ∙ IsGroupHom.presinv (snd (multₗHom V (pos d))) _
          ∙ cong A.-_ (sym (multiply G x d (suc a)))) ∙ A.+InvL _

  abstract
    exponent : Generated V → Divisible d G → T.∥ Bound ∥₁
    exponent h q = T.map scalar (F.scalar {W = V} idGroupHom h q)
