{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeCommon where

-- For every normalized relative lift a, each admissible realization
-- already vanishes in slots three and five on a. To see this, compare
-- with the opposite value on γ. In particular any two realizations
-- can be tested on a single a with prescribed m and t.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import ThreeCellNormalized using (D; x)
open import ThreeCellLines using (third; top-class)
open import HopfWitnesses using (suspended)
open import DyadicPowers using (dyadic)
open import StableTower using (T₁₂)
open import KappaNuSquare using (X; κν²; period)
open import TwentyChosenHalf using (half; double)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import TwentyNormalize using (orient)
open import TwentyRelativeDomain using (module I)
import DifferenceOfHalves
import TwentyRelativeStart
import TwentyRelativeBranches
import TwentyRelativePair
import TwentyRelativeTransfer
import TwentySixthCoordinate
open ST using (∣_∣₂)

private
  module G = GroupStr (snd X)
  module H = DifferenceOfHalves.At X (π'-comm 64 {A = S₊∙ 46}) κν² half period double orient

  abstract
    either : {P : Type₀} (x y z : fst X) → dyadic X 1 x ≡ dyadic X 1 y →
      z ≡ x G.· G.inv y → (z ≡ κν² → P) → (x ≡ y) ⊎ P
    either x y z d p k = Sum.rec
      (λ a → inl (H.equal x y z p (p ∙ a))) (λ b → inr (k (p ∙ b))) (H.cases x y d)

module Over (t : T₁₂) where
  open TwentyRelativeStart.Over t using
    (Oriented; value; Good; Realization; Start; Fold; module For; module One; module C)
  private module Pair = TwentyRelativePair.Over t false

  m = C.m ∘∙ (C.p ∘∙ C.projection)
  s = I.s ∘∙ (C.q ∘∙ C.projection)

  Edges : Realization → (D →∙ C.next) → Type₀
  Edges v a = (∣ fst (v (3 , tt)) ∘∙ a ∣₂ ≡ 0ₕ∙ 60) × (∣ fst (v (5 , tt)) ∘∙ a ∣₂ ≡ 0ₕ∙ 63)

  module At (b : Oriented) (u : Good b) (a : D →∙ C.next) (p : For.Projection b a) (f : Fold a) where
    private module L = For.V b

    abstract
      base : ∣ m ∘∙ a ∣₂ ≡ ∣ x ∣₂
      base = cong ∣_∣₂ (∘∙-assoc C.m (C.p ∘∙ C.projection) a
        ∙ cong (C.m ∘∙_) (∘∙-assoc C.p C.projection a ∙ cong (C.p ∘∙_) p ∙ L.left)) ∙ One.base b

      top : ∣ s ∘∙ a ∣₂ ≡ third
      top = cong ∣_∣₂ (∘∙-assoc I.s (C.q ∘∙ C.projection) a
        ∙ cong (I.s ∘∙_) (∘∙-assoc C.q C.projection a ∙ cong (C.q ∘∙_) p ∙ L.right))
        ∙ sym (top-class suspended)

    module ForRealization (v : Realization) where
      private
        module B = TwentyRelativeBranches.Over.At t v
        module J = TwentyRelativeTransfer.Over.At t false v
        prop : isProp (Edges v a)
        prop = isProp× (ST.squash₂ _ _) (ST.squash₂ _ _)

        module Compare (b′ : Oriented) (u′ : Good b′) (x′ : B.Map) (p′ : B.Display b′ x′) where
          module R = Pair.For b′ b u′ u
          module W = R.Witness
          A = B.step ∘∙ x′
          Alternative = (value (fst b′) ≡ value (fst b)) ⊎ Edges v a

          module Along (z : R.Witness) (i : W.first z ≡ A) (j : W.second z ≡ a) where
            abstract
              high : R.image z ≡ κν² → Edges v a
              high d = subst (Edges v) j (J.edges x′ (W.first z) (W.second z) (W.δ z)
                (cong ∣_∣₂ (sym i)) (W.diff z) (W.y z) (W.lifted z) (W.bottom-zero z) d)

              decide : Alternative
              decide = either {Edges v a} (value (fst b′)) (value (fst b)) (R.image z)
                (snd (snd b′) ∙ sym (snd (snd b))) (W.evaluate z) high

          abstract
            obtain : T.∥ Alternative ∥₁
            obtain = T.map (λ { (z , i , j) → Along.decide z i j })
              (R.compare A a (fst p′) p (snd p′) f)

        test : (z : B.Branch) → T.∥ (B.tag z ≡ value (fst b)) ⊎ Edges v a ∥₁
        test (b′ , u′ , x′ , p′) = Compare.obtain b′ u′ x′ p′

      abstract
        clear : T.∥ Start v ∥₁ → Edges v a
        clear p₀ = T.rec prop (λ k → T.rec prop (λ z →
          T.rec prop (Sum.rec (λ e → T.rec prop (λ { (w , d) →
            T.rec prop (Sum.rec (λ g → Empty.rec (d (g ∙ sym e))) (λ r → r)) (test w) })
              (B.other z)) (λ r → r)) (test z)) (B.begin k)) p₀

  Common = Σ[ a ∈ (D →∙ C.next) ] (∣ m ∘∙ a ∣₂ ≡ ∣ x ∣₂) × (∣ s ∘∙ a ∣₂ ≡ third)
    × ((v : Realization) → T.∥ Start v ∥₁ → Edges v a)

  abstract
    exists : T.∥ Common ∥₁
    exists = T.rec T.squash₁ (λ { (b , u) → T.map
      (λ { (a , p , f) → a , At.base b u a p f , At.top b u a p f ,
        At.ForRealization.clear b u a p f }) (One.exists b u) })
      (TwentySixthCoordinate.Over.normalized t)
