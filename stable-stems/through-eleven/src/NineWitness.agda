{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineWitness where

private
  module ElevenThird where
    -- The shuffle puts three times each bracket value in the image
    -- of π₂₄ S²⁰, which vanishes.  Cancellation in the Moore space
    -- therefore reduces divisibility by three to a twofold test.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import HopfKernel.Brunerie using (module Critical)
    open import StableStems.Vanishing using (fourth-stem)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import HigherStems.ScalarComposition using (degree; target-degree)
    open import MooreThirteen using (d; G; Z; inc; exact)
    open import BetaOne as B using (α₁)
    import HigherStems.Toda as Toda
    import TodaTorsion
    import ElevenReversed
    open ST using (∣_∣₂)
    open IsGroupHom

    Nine = T.∥ Σ[ x ∈ fst G ] (pos 9 ℤ[ G ]· x ≡ 1π' 24) × (¬ (pos 3 ℤ[ G ]· x ≡ 1π' 24)) ∥₁

    private
      module A = Critical 10
      module M = GroupStr (snd Z)
      i = π'∘∙Hom 23 inc
      post = π'∘∙Hom 23 d
      j = α₁ 15
      δ = degree 19 3

      abstract
        suspended : (x : fst A.G) → fst post (fst A.E x) ≡ pos 3 ℤ[ G ]· fst A.E x
        suspended = ST.elim (λ _ → ST.isSetPathImplicit) λ u → target-degree u 3

        scalar : (x : fst G) → fst post x ≡ pos 3 ℤ[ G ]· x
        scalar x = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (fst post) (sym t)
          ∙ suspended v ∙ cong (pos 3 ℤ[ G ]·_) t }) (A.suspension-onto x)

        divide : (m : fst G) → ¬ (m ≡ 1π' 24) → pos 3 ℤ[ G ]· m ≡ 1π' 24 →
          pos 2 ℤ[ Z ]· fst i m ≡ 1π' 24 → Nine
        divide m nz three two = T.map (λ { (x , e) → witness x (sym (scalar x) ∙ e) })
          (exact m (sym (M.·IdR _) ∙ cong (fst i m M.·_) (sym two)
            ∙ sym (homPresℤ· i m (pos 3)) ∙ cong (fst i) three ∙ pres1 (snd i)))
          where
          witness : (x : fst G) → pos 3 ℤ[ G ]· x ≡ m →
            Σ[ y ∈ fst G ] (pos 9 ℤ[ G ]· y ≡ 1π' 24) × (¬ (pos 3 ℤ[ G ]· y ≡ 1π' 24))
          witness x t = x , (multiply G x 3 3 ∙ cong (pos 3 ℤ[ G ]·_) t ∙ three) ,
            λ p → nz (sym t ∙ p)

    module At (b : S₊∙ 20 →∙ S₊∙ 13) where
      module K = Toda.Bracket b δ j
      private
        module F = TodaTorsion.For b δ j
        module S = F.Shift (isConnectedSubtr 3 11 (sphereConnected 13)) 3 (B.three 15)
        p = π'∘∙Hom 23 b
      abstract
        period : (m : fst G) → K.Member m → pos 3 ℤ[ G ]· m ≡ 1π' 24
        period m h = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
          ∙ cong (fst p) (isContr→isProp (fourth-stem 14) v (1π' 24)) ∙ pres1 (snd p) })
          (S.factor m h)

    abstract
      lift : (b : S₊∙ 20 →∙ S₊∙ 13) →
        pos 3 ℤ[ π'Gr 19 (S₊∙ 13) ]· ∣ b ∣₂ ≡ 1π' 20 → ¬ (∣ b ∣₂ ≡ 1π' 20) →
        (m : fst G) → Toda.Bracket.Member b δ j m → pos 2 ℤ[ Z ]· fst i m ≡ 1π' 24 → Nine
      lift b three nz m h = divide m
        (λ e → ElevenReversed.live b three nz (subst (Toda.Bracket.Member b δ j) e h))
        (At.period b m h)

-- The two end brackets add to the middle bracket. After inclusion
-- into M their values are opposite. The middle bracket is therefore
-- divisible by three, and reversal shows it is nonzero.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
import Cubical.HITs.PropositionalTruncation as T
open import MooreThirteen using (Z)
open import SeventhSigns using (module First; module Last; first; last)
import MooreLetters
import MooreCancel
import ElevenPinch

private
  module Given (s : First.Signs) (t : Last.Signs) where
    module A = MooreLetters.At s
    abstract
      witness : ElevenThird.Nine
      witness = T.rec2 T.squash₁ (λ { w (f , e , l , r , m , p) →
        ElevenThird.lift f (cong (pos 3 ℤ[ First.G ]·_) e ∙ A.period)
          (λ z → A.live (sym e ∙ z)) (fst m) (snd m)
          (cong (pos 2 ℤ[ Z ]·_) (MooreCancel.With.vanishes s t w f e l r (fst m) p)
          ∙ rUnitℤ· Z (pos 2)) }) A.exists (ElevenPinch.addition A.b A.period)

abstract
  order-nine : ElevenThird.Nine
  order-nine = T.rec2 T.squash₁ Given.witness first last
