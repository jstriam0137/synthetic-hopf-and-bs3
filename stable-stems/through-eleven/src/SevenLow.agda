{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenLow where

private
  module SevenLowChart where
    private
      module PrimeImage where
        -- A cyclic multiple of exponent p bounds all p-power torsion,
        -- provided the multiplier is invertible on the kernel of p.
        open import Cubical.Foundations.Prelude
        open import Cubical.Foundations.Function using (_∘_; idfun)
        open import Cubical.Data.Nat using (ℕ; suc)
        open import Cubical.Data.Int.Base using (ℤ; pos)
        open import Cubical.Data.Sigma using (_×_)
        open import Cubical.Data.Unit using (tt)
        import Cubical.HITs.PropositionalTruncation as T
        open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
        open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm)
        open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
        open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
        open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
        open import StemSeven.TorsionTransfer using (Comm; module Torsion)
        open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; source-bound)
        open import StemThree.CyclicPower using (module Generated)
        open import PrimeTransfer using (Reduced; module Powers)

        module At (n : ℕ) (G : Group₀) (c : Comm G) (f : GroupHom G G)
          (cyclic : T.∥ Σ[ a ∈ fst G ] (pos (suc (suc n)) ℤ[ G ]· a ≡ GroupStr.1g (snd G)) ×
            ((x : fst G) → T.∥ Σ[ k ∈ ℤ ] fst f x ≡ k ℤ[ G ]· a ∥₁) ∥₁)
          (i : ℕ) (back : (x : fst G) → pos (suc (suc n)) ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
            pos i ℤ[ G ]· fst f x ≡ x) where
          d = suc n
          p = suc d
          module M = GroupStr (snd G)
          module B = Torsion G c p

          private
            abstract
              bound : ImageBound p (fst f)
              bound l u = T.rec T.squash₁ (λ { (a , e , spans) →
                let h = Generated.hom G a d e
                in image-via (fst f) (fst h)
                  (λ x → T.map (λ { (k , q) → (k ℤ[ ℤGroup/ p ]· (1 , tt)) ,
                    homPresℤ· h (1 , tt) k ∙ cong (k ℤ[ G ]·_) (M.·IdR a) ∙ sym q }) (spans x))
                  (source-bound (fst h) (λ n v → T.∣ v , (λ _ _ r → r) ∣₁)) l u }) cyclic

              kills : (x : fst G) → fst B.scale (fst f x) ≡ M.1g
              kills x = T.rec (M.is-set _ _) (λ { (a , e , spans) →
                T.rec (M.is-set _ _) (λ { (k , q) → cong (fst B.scale) q
                  ∙ homPresℤ· B.scale a k ∙ cong (k ℤ[ G ]·_) e ∙ rUnitℤ· G k })
                  (spans x) }) cyclic

          abstract
            small : Bound p (fst B.group)
            small l u = T.map (λ { (label , ctrl) → label , λ j k q →
              kerGroup≡ B.scale (sym (back _ (snd (u j))) ∙ cong (pos i ℤ[ G ]·_) (ctrl j k q)
                ∙ back _ (snd (u k))) }) (bound l (fst ∘ u))

            in-image : (x : fst G) → isInIm f x → fst B.scale x ≡ M.1g
            in-image x = T.rec (M.is-set _ _) λ { (z , q) → cong (fst B.scale) (sym q) ∙ kills z }

            reduced : Reduced p G
            reduced x e = sym (back (fst B.scale x) e)
              ∙ cong (pos i ℤ[ G ]·_) (homPresℤ· f x (pos p) ∙ kills x)
              ∙ rUnitℤ· G (pos i)

          open Powers p G reduced public

    -- The full 7-primary subgroup of π₁₄(S³), marked by the obstruction
    -- to passing from CP⁶ to CP⁷.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import StemThree.CyclicPower using (module Generated)
    open import StableStems.ClassicalLow using (first)
    open import SevenIncidence using (stages; Long)
    import CircleDecomposition
    import CellPowers
    open import Cubical.Algebra.Group.Morphisms using (isInIm)
    import SeventhMark
    import CyclicTests
    import CircleTop
    open import SeventhProjective using (G)
    open import Cubical.Data.Nat using (ℕ)
    module With (n : ℕ)
      (back : (x : fst G) → pos 7 ℤ[ G ]· x ≡ 1π' 14 →
        pos 4 ℤ[ G ]· fst (SeventhMark.scale n) x ≡ x)
      (kill : (t : Long) → CellPowers.Period n (CircleDecomposition.On.X₁₁ t))
      (element : fst G) (nonzero : ¬ (element ≡ 1π' 14)) (image : isInIm (SeventhMark.scale n) element) where
      scale = SeventhMark.scale n
      comm : Comm G
      comm = π'-comm 12 {A = S₊∙ 3}
      module Seven = Torsion G comm 7

      abstract
        upper : CircleTop.Cyclic (fst scale)
        upper = T.rec T.squash₁ (λ t → CircleTop.On.upper t n
          (kill t) (Chart.period 1 CircleTop.B (first 9))) stages

      module Low = PrimeImage.At 5 G comm scale upper 4 back
      open Low public using (small; reduced; reduce)

      abstract
        period : pos 7 ℤ[ G ]· element ≡ 1π' 14
        period = Low.in-image element image

      mark : fst Seven.group
      mark = element , period

      private
        module M = GroupStr (snd Seven.group)
        module Map = Generated Seven.group mark 6 (kerGroup≡ Seven.scale period)
        module Test = CyclicTests.Test 6 (1 , tt) (1 , tt)
        abstract
          detects : ¬ (fst Map.hom (1 , tt) ≡ M.1g)
          detects q = nonzero (cong fst (sym (M.·IdR mark) ∙ q))

      chart : GroupEquiv (ℤGroup/ 7) Seven.group
      chart = Test.For.chart tt Map.hom detects detects small

      at-one : fst (fst chart) (1 , tt) ≡ mark
      at-one = M.·IdR mark

private
  module SevenInverse where
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemSeven.TorsionTransfer using (Inverse; inverse)
    open import StemThree.TwoPrimaryReadout using (multiply)

    -- 4 · 2 · 34560 = 1 + 39497 · 7.
    private
      cancel : (d : ℕ) (u : Inverse 7 (2 Cubical.Data.Nat.· d)) →
        (G : Group₀) (x : fst G) → pos 7 ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
        pos (fst u) ℤ[ G ]· (pos 2 ℤ[ G ]· (pos d ℤ[ G ]· x)) ≡ x
      cancel d (i , v) G x p = cong (pos i ℤ[ G ]·_) (sym (multiply G x 2 d)) ∙ v G x p

    abstract
      back : (G : Group₀) (x : fst G) → pos 7 ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
        pos 4 ℤ[ G ]· (pos 2 ℤ[ G ]· (pos 34560 ℤ[ G ]· x)) ≡ x
      back = cancel 34560 (inverse 7 69120 4 39497 refl)

private
  module SevenCirclePeriod where
    -- An upper exponent prime to seven in the preceding dimension.
    open import Cubical.Foundations.Prelude
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import StemSeven.CircleExponents using (Exponent)
    open import SevenIncidence using (Long; stages)
    import CircleDecomposition
    import SevenSkeletal

    module On (t : Long) = CircleDecomposition.On.At t 34560 (SevenSkeletal.On.kill (Long.e t))

    abstract
      thirteen : Exponent 34560 (π'Gr 12 (S₊∙ 3))
      thirteen x = T.rec (ST.squash₂ _ _) (λ t → On.thirteen t x) stages

-- Instantiate the two bounds only here. Keeping the skeletal
-- multiplier variable in SevenLowChart avoids normalizing large powers.
open import Cubical.Foundations.Prelude
open import SevenIncidence using (Long)
import SevenSkeletal
open import SeventhWitness public using (G; scale)
open SeventhWitness.At SevenCirclePeriod.thirteen public using (element; nonzero; image; agrees)

open SevenLowChart.With 34560 (SevenInverse.back G)
  (λ t → SevenSkeletal.On.kill (Long.e t)) element nonzero image public
  using (comm; module Seven; upper; small; reduced; reduce; period; mark; chart; at-one)
