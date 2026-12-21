{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DeltaNuSquare where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Sum.Base as Sum
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import FifthBoundaryBinary using (E₅)
open import SixthReflection using (E₆)
open import ThirteenFive using (A)
open import ThirteenSeven using (A₇)
open import ThirteenBinary using (δν²)
open import FiveFibre using (James; Agreement)
open import JamesEighteen using (H)
import JamesCube as Cube
import JamesEighteen
import FiveJames
import SixthReflection as Six
import FifthBoundaryBinary as Five
import FifthOnto
import SixthKernelEpsilon as Epsilon
import SixthKernelHalf as Half
import NineKernel
import ThirteenBinary as Binary
open IsGroupHom

-- H₅ kills the kernel of E₆E₅. Indeed ker E₅ consists of suspensions,
-- and the possible extra class in ker E₆ is divisible by two.
double = compGroupHom E₅ E₆

private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd Cube.Y)
  module Z = GroupStr (snd Six.A)
  module U = GroupStr (snd A₇)

module At (h : James) (p : Agreement h) where
  private
    f = H h
    abstract
      first : (x : fst A) → isInKer E₅ x → isInKer f x
      first x r = T.rec (Y.is-set _ _) (λ { (v , _ , t) → cong (fst f) (sym t)
        ∙ JamesEighteen.On.killed h p v }) (Five.kernel₂ x r)

      even : (x y : fst A) → fst E₅ x ≡ fst E₅ (pos 2 ℤ[ A ]· y) → isInKer f x
      even x y r = let z = pos 2 ℤ[ A ]· y in
        sym (Y.·IdR (fst f x))
        ∙ cong (fst f x Y.·_) (sym (presinv (snd f) z
          ∙ cong Y.inv (homPresℤ· f y (pos 2) ∙ NineKernel.two (fst f y))
          ∙ GroupTheory.inv1g Cube.Y))
        ∙ sym (pres· (snd f) x (X.inv z))
        ∙ first (x X.· X.inv z) (pres· (snd E₅) x (X.inv z)
          ∙ cong₂ Z._·_ r (presinv (snd E₅) z) ∙ Z.·InvR _)

  abstract
    kernel : (x : fst A) → isInKer double x → isInKer f x
    kernel x r = T.rec (Y.is-set _ _) (Sum.rec (first x) λ t →
      T.rec (Y.is-set _ _) (λ { (v , q) → T.rec (Y.is-set _ _) (λ { (y , e) →
        even x y (t ∙ sym q ∙ cong (pos 2 ℤ[ Six.A ]·_) (sym e)
          ∙ sym (homPresℤ· E₅ y (pos 2))) }) (FifthOnto.onto (fst Half.by-ν v)) }) Half.half)
      (Epsilon.kernel (fst E₅ x) r)

    realizes : T.∥ Σ[ x ∈ fst A ] (fst f x ≡ Cube.q) × (fst double x ≡ δν²) ∥₁
    realizes = T.rec T.squash₁ (λ { (x , q , t) →
      T.map (Sum.rec (λ r → Empty.rec (Cube.live (sym q ∙ kernel x r)))
        (λ r → x , q , r)) (Binary.kernel (fst double x) t) }) (Cube.At.realize h p)

    nonzero : ¬ (δν² ≡ U.1g)
    nonzero t = T.rec Empty.isProp⊥ (λ { (x , q , r) → Cube.live (sym q ∙ kernel x (r ∙ t)) }) realizes

abstract
  nonzero : ¬ (δν² ≡ U.1g)
  nonzero t = T.rec Empty.isProp⊥ (λ { (h , p) → At.nonzero h p t }) FiveJames.extension
