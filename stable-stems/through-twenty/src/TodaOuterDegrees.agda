{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaOuterDegrees where

-- Compare a multiple of ⟨f,g,h⟩ with f⟨d,a,bh⟩ when the
-- right multiple of g factors as ab. Only the intermediate
-- class in the target sphere has to be a suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (degree; target-degree)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import TodaCoset
import TodaLifting
import TodaTailMultiple
open ST using (∣_∣₂)

module At {n k m r : ℕ} {V : Pointed₀}
    (f : S₊∙ (suc k) →∙ S₊∙ (suc (suc n)))
    (g : S₊∙ (suc m) →∙ S₊∙ (suc k))
    (h : S₊∙ (suc r) →∙ S₊∙ (suc m))
    (a : V →∙ S₊∙ (suc k)) (b : S₊∙ (suc m) →∙ V)
    (u v : ℕ) where
  private
    e = degree (suc n) u
    d = degree k u
    p = degree m v
    q = degree r v
  E = suspMapπ'Hom {A = S₊∙ (suc n)} r
  module A = Toda.Bracket f g h
  module B = Toda.Bracket d a (b ∘∙ h)
  module C = Toda.Bracket (f ∘∙ d) (a ∘∙ b) h using (Member)
  module Q = TodaCoset.For (f ∘∙ d) (a ∘∙ b) h
  post = π'∘∙Hom (suc r) f

  private
    module First = TodaTailMultiple.On f g h v using (module Q; module Take; scale)
    module Swap = Natural.SameRightClass f g (h ∘∙ q) (p ∘∙ h) using (member)
    module Right = TodaLifting.Right f g p h using (member)
    module Left = Natural.Post e f (g ∘∙ p) h using (module Target; class-map; member)
    module Replace = Variation.SameLeftClass (e ∘∙ f) (f ∘∙ d) (g ∘∙ p) h using (member)
    module Apply = Natural.Post f d a (b ∘∙ h) using (member)
    module Last = TodaLifting.Right (f ∘∙ d) a b h using (member)

    abstract
      degree-on-image : (x : fst Q.G) → isInIm E x → Left.class-map x ≡ pos u ℤ[ Q.G ]· x
      degree-on-image x t = T.rec (ST.squash₂ _ _) (λ { (w , l) → subst
        (λ y → Left.class-map y ≡ pos u ℤ[ Q.G ]· y) l (on w) }) t
        where
        on : (w : fst (π'Gr r (S₊∙ (suc n)))) →
          Left.class-map (fst E w) ≡ pos u ℤ[ Q.G ]· fst E w
        on = ST.elim (λ _ → ST.isSetPathImplicit) (λ w → target-degree w u)

  module With (left : ∣ e ∘∙ f ∣₂ ≡ ∣ f ∘∙ d ∣₂)
      (right : ∣ h ∘∙ q ∣₂ ≡ ∣ p ∘∙ h ∣₂)
      (middle : ∣ g ∘∙ p ∣₂ ≡ ∣ a ∘∙ b ∣₂) where
    abstract
      outer : (x : fst Q.G) → A.Member x → isInIm E (pos v ℤ[ Q.G ]· x) →
        C.Member (pos (u · v) ℤ[ Q.G ]· x)
      outer x m h₀ =
        let y = pos v ℤ[ Q.G ]· x
            l = Swap.member right y (subst First.Q.B.K.Member (First.scale x) (First.Take.member x m))
            r = Right.member y l
            s = subst Left.Target.Member (degree-on-image y h₀ ∙ sym (multiply Q.G x u v))
                  (Left.member y r)
            t = Replace.member left _ s
        in T.rec T.squash₁ (λ path → subst (λ z → Toda.Bracket.Member (f ∘∙ d) z h (pos (u · v) ℤ[ Q.G ]· x)) path t)
          (Iso.fun ST.PathIdTrunc₀Iso middle)

      compare : (x : fst Q.G) → A.Member x → isInIm E (pos v ℤ[ Q.G ]· x) →
        (y : fst Q.R) → B.Member y →
        Q.Coset (pos (u · v) ℤ[ Q.G ]· x) (fst post y)
      compare x m h₀ y t = Q.difference (_ , outer x m h₀) (_ , Last.member _ (Apply.member y t))
