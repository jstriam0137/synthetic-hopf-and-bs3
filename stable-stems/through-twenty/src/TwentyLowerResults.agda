{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyLowerResults where

-- Construct the chart on S⁵ and fix the order-32 axis on S⁶.
-- Here the existence of the binary chart suffices. TwentySixthMarked
-- gives the explicit integral equivalence on S⁶.

import Cubical.HITs.PropositionalTruncation as T

private module TwentySixthWitness where
  -- A four-element suspension image has exponent at most four.
  -- A class whose stable image has order four therefore generates
  -- the image. Correct its order along the cyclic kernel.

  private module BinaryImageOrder where
    -- Bound the dyadic order of an image using cyclic subgroups.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.Relation.Nullary using (¬_; Discrete; yes; no)
    import Cubical.Data.Empty as Empty
    open import Cubical.Algebra.Group.Base using (Group₀)
    open import Cubical.Algebra.Group.Morphisms using
      (GroupHom; GroupEquiv; IsGroupHom; isInKer; isInjective; isSurjective; bijIso)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; BijectionIsoToGroupEquiv)
    open import StemThree.FiniteFamilyBound using (ImageBound)
    open import StemThree.BoundExhaustion using (exhausts)
    open import DyadicPowers using (module Op; dyadic; size)
    open import CyclicDyadic using (module Powers; module At)
    open import Cubical.Data.Nat.Order using (_<_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Data.Fin.Properties using (pigeonhole)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import DyadicScale using (doubles)
    open import ThreeByThree using (Period)

    module Along (r m : ℕ) (e : size (suc r) ≡ 2 + m) where
      module A = At r m e
      open A public using (C; middle; one)
      module Given {H G : Group₀} (v : GroupHom H G) (n : ℕ) (lt : n < 2 + m)
        (small : ImageBound n (fst v)) (t : fst H) (let x = fst v t)
        (period : dyadic G (suc r) x ≡ Op.1g G) where
        module L = A.Into {G} x period
        open L using (f)
        private
          abstract
            faithful : ¬ (dyadic G r x ≡ Op.1g G) → isInjective f
            faithful live y h = Powers.reduce C f (suc r) y on-two h (A.period y)
              where
              on-two : (z : fst C) → isInKer f z → Op.twice C z ≡ Op.1g C → z ≡ Op.1g C
              on-two z k t with A.classify z t
              ... | inl p = p
              ... | inr p = Empty.rec (live (sym L.mark ∙ cong (fst f) (sym p) ∙ k))

            bound : ¬ (¬ (dyadic G r x ≡ Op.1g G))
            bound nz = T.rec Empty.isProp⊥ (λ { (w , q) →
              let i , j , diff , p = pigeonhole lt w in
              diff (isInjective→isMono f (faithful nz) {x = i} {y = j}
                (sym (homPresℤ· v t (pos (fst i))) ∙ q i j p ∙ homPresℤ· v t (pos (fst j)))) })
              (small (2 + m) (λ i → pos (fst i) ℤ[ H ]· t))

        abstract
          reduce : Discrete (fst G) → dyadic G r x ≡ Op.1g G
          reduce test with test (dyadic G r x) (Op.1g G)
          ... | yes p = p
          ... | no q = Empty.rec (bound q)

    module Four {G H : Group₀} (f : GroupHom G H)
      (small : ImageBound 4 (fst f)) (test : Discrete (fst H)) where
      private module A = Along
      abstract
        order : (x : fst G) → Period 32 H (fst f x) → Period 4 H (fst f x)
        order x h = sym (doubles H 2 (fst f x))
          ∙ A.Given.reduce 2 6 refl f 4 (3 , refl) small x
            (A.Given.reduce 3 14 refl f 4 (11 , refl) small x
              (A.Given.reduce 4 30 refl f 4 (27 , refl) small x
                (doubles H 5 (fst f x) ∙ h) test) test) test

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Morphisms
  open import ThreeByThree using (send; Period)
  open import BinaryAscent using (Lower)
  open import BinaryBounds using (Upper)
  open import KernelLabels using (restricted)
  open import OddSphereFiniteness using (module Odd)
  open import SuspensionComposition using (iterate)
  open import SuspensionThrough using (split)
  open import TwentySeventhCut using (A₆; A₇; E₆; c₆; c₇)
  open import TwentySixthChart using (Binary; Model; Short)
  import TwentySixthChart
  import TwentySixthLine

  import IndexedSuspensions as I

  up = iterate 25 5 40
  X = π'Gr 65 (S₊∙ 46)
  AtFour : fst A₆ → Type₀
  AtFour v = Period 32 A₆ v × (¬ Period 2 X (fst up v))

  module From (low : Lower {A₆} 128 c₆) (b : Upper {A₇} 8 c₇) where
    module C = TwentySixthChart.At low b
    private
      module U = BinaryImageOrder.Four (restricted c₆ E₆ 5) (TwentySixthLine.image b 5)
        (isFinSet→Discrete (Odd.finite 2 19))

    abstract
      order : (v : fst A₆) → Period 32 A₆ v → Period 4 A₇ (fst E₆ v)
      order v p = U.order (v , p) (send {n = 32} E₆ v p)

      lift : (v : fst A₆) → AtFour v →
        Σ[ w ∈ fst A₆ ] Short w × (fst E₆ w ≡ fst E₆ v)
      lift v (p , q) = C.correct v p (order v p) λ t → q
        (subst (Period 2 X) (sym (I.Classes.unpack 65 45 _ _ (split 25 5 1 39 v)))
          (send {n = 2} (iterate 26 6 39) (fst E₆ v) t))

      chart : T.∥ Σ[ v ∈ fst A₆ ] AtFour v ∥₁ →
        T.∥ GroupEquiv Model Binary ∥₁
      chart = T.map (λ { (v , t) → let w , p , _ = lift v t in C.With.chart w p })

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import TwentyLowerIntegral public
open import TwentySixthChart using (Model; Binary; Short)
open import Cubical.Data.Sigma using (_×_)
open import DyadicPowers using (module Op)
open import KappaNuSquare using (X)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import TwentySixthHalf using (Double)
import IndexedSuspensions as I
open import TwentySixthExact using (A₆)
import TwentySixthHalf

import TwentyLowerAscent
import TwentyMiddleSizes

module Witness = TwentySixthHalf.Given Power.exponent
module Four = TwentySixthWitness.From TwentyLowerAscent.six TwentyMiddleSizes.seven

Marked = Σ[ v ∈ fst A₆ ] Short v × Double v

abstract
  normalize : (v : fst A₆) → Double v → Marked
  normalize v p =
    let w = Witness.P.project v
        d = Witness.doubles-to v p
        u , t , e = Four.lift w (Witness.P.order v , TwentySixthHalf.long w d)
        h = I.Classes.unpack 65 45 _ _ (split 25 5 1 39 u)
          ∙ cong (fst (iterate 26 6 39)) e
          ∙ sym (I.Classes.unpack 65 45 _ _ (split 25 5 1 39 w))
    in u , t , cong (Op.twice X) h ∙ d

  marked : T.∥ Marked ∥₁
  marked = T.map (λ { (v , t) → normalize v t }) TwentySixthHalf.value

  binary : T.∥ GroupEquiv Model Binary ∥₁
  binary = T.map (λ { (v , t , _) → Six.With.chart v t }) marked
