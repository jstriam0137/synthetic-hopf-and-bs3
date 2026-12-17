{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenThreePrimary where

private
  module ElevenCount where
    -- An upper bound for the 27-torsion of π₁₆(S⁵). A cubic invariant
    -- has at most three values there. In its kernel, lifting along the
    -- first two James stages reduces the count to π₁₄(S³).
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Nat.Base using (ℕ)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInIm; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom; GroupEquiv→GroupHom; makeIsGroupHom)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
    open import StemSeven.ThirdBound using (third)
    open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; image-postcompose)
    open import StemThree.GroupImageBound using (extension; kernel-read)
    open import HigherStems.HopfPrimary using (module Three)
    open import ElevenCubic using (A; D; R; bottom)
    open import ElevenPrimary using (module Strip)
    open import ThreeByThree using (send)
    open import Cubical.Algebra.Group.Base using (Group₀)
    import FiveLow
    import ThreeOnThree as Low
    import RimThree as S

    module K = Torsion A (π'-comm 14 {A = S₊∙ 5}) 27

    private
      module L = Strip S.D (π'-comm 12 {A = S₊∙ 3})
      inclusion : GroupHom K.group A
      inclusion = fst , makeIsGroupHom (λ _ _ → refl)

      -- Stabilize the known three-value bound for multiplication by
      -- eight on π₈(S⁵), then cancel eight on the 27-torsion.
      module Third (e : GroupEquiv (Three.G 0) D) where
        stabilize = GroupEquiv→GroupHom e
        eight : fst D → fst D
        eight x = pos 8 ℤ[ D ]· x
        abstract
          image : ImageBound 3 eight
          image = image-via eight (λ x → fst stabilize (pos 8 ℤ[ Three.G 0 ]· x))
            (λ x → T.∣ invEq (fst e) x , homPresℤ· stabilize _ (pos 8)
              ∙ cong eight (secEq (fst e) x) ∣₁)
            (image-postcompose (pos 8 ℤ[ Three.G 0 ]·_) (fst stabilize) third)

          short : (h : GroupHom A D) → ImageBound 3 (fst (compGroupHom inclusion h))
          short h = image-via (fst (compGroupHom inclusion h)) eight
            (λ { (x , p) → T.∣ pos 17 ℤ[ D ]· fst h x ,
              snd (inverse 27 17 8 5 refl) D (fst h x) (send {n = 27} h x p) ∣₁ }) image

      -- Lift along both maps under truncation, then divide out
      -- the four factors prime to 3 using their separate inverses.
      module Count (V B W : Group₀) (c : Comm V)
        (j : GroupHom W V) (i : GroupHom B W)
        (a b m n : ℕ) (ia : Inverse 27 a) (ib : Inverse 27 b)
        (im : Inverse 27 m) (in' : Inverse 27 n)
        (cover : (w : fst W) → isInIm i (pos b ℤ[ W ]· w))
        (small : ImageBound 3 (λ (x : fst B) → pos n ℤ[ B ]· (pos m ℤ[ B ]· x)))
        (h : GroupHom V D)
        (lifts : (x : fst V) → isInKer h x → isInIm j (pos a ℤ[ V ]· x)) where
        module X = Torsion V c 27
        scale = Torsion.scale V c
        inc : GroupHom X.group V
        inc = fst , makeIsGroupHom (λ _ _ → refl)
        first = scale a
        both = compGroupHom first (scale b)
        clean = compGroupHom (scale m) (scale n)
        cleaned = compGroupHom inc (compGroupHom both clean)
        q = compGroupHom inc h
        r = compGroupHom i j
        low : fst B → fst B
        low x = pos n ℤ[ B ]· (pos m ℤ[ B ]· x)
        value : fst B → fst V
        value x = fst r (low x)

        abstract
          cancel : (k : ℕ) → Inverse 27 k → (f : GroupHom V V) (x y : fst X.group) →
            pos k ℤ[ V ]· fst f (fst x) ≡ pos k ℤ[ V ]· fst f (fst y) → fst f (fst x) ≡ fst f (fst y)
          cancel k (l , u) f (x , p) (y , t) e =
            sym (u V (fst f x) (send {n = 27} f x p)) ∙ cong (pos l ℤ[ V ]·_) e
              ∙ u V (fst f y) (send {n = 27} f y t)

          reflect : (x y : fst X.group) → fst cleaned x ≡ fst cleaned y → x ≡ y
          reflect x y e = kerGroup≡ X.scale
            (cancel a ia idGroupHom x y (cancel b ib first x y
              (cancel m im both x y (cancel n in' (compGroupHom both (scale m)) x y e))))

          compare : (x : fst X.group) (w : fst W) (u : fst B) →
            fst j w ≡ fst first (fst x) → fst i u ≡ pos b ℤ[ W ]· w →
            value u ≡ fst cleaned x
          compare x w u t p = homPresℤ· r (pos m ℤ[ B ]· u) (pos n)
            ∙ cong (pos n ℤ[ V ]·_) (homPresℤ· r u (pos m))
            ∙ cong (fst clean) (cong (fst j) p ∙ homPresℤ· j w (pos b)
                ∙ cong (pos b ℤ[ V ]·_) t)

          kernel : ImageBound 3 (kernel-read cleaned q)
          kernel = image-via (kernel-read cleaned q) value (λ { (x , p) →
            T.rec T.squash₁ (λ { (w , t) → T.map
              (λ { (u , z) → u , compare x w u t z }) (cover w) }) (lifts (fst x) p) })
            (image-postcompose low (fst r) small)

          count : ImageBound 3 (fst q) → Bound 9 (fst X.group)
          count short l f = T.map (λ { (label , t) → label ,
            λ i j p → reflect (f i) (f j) (t i j p) })
            (extension cleaned q {m = 3} {n = 3} short kernel l f)

      abstract
        small : ImageBound 3 (fst L.clean)
        small l f = T.map (λ { (label , t) → label , λ i j p → cong fst (t i j p) })
          (Low.small l (λ i → fst L.clean (f i) , Low.period (fst L.clean (f i))
            (L.strip (f i) (FiveLow.bound (f i)))))

    abstract
      bound : (h : GroupHom A D) →
        ((x : fst A) → isInKer h x → isInIm bottom (pos 4 ℤ[ A ]· x)) → Bound 9 (fst K.group)
      bound h lifts = Count.count A S.D R (π'-comm 14 {A = S₊∙ 5}) bottom S.lift 4 16 64 448
        (inverse 27 4 7 1 refl) (inverse 27 16 22 13 refl)
        (inverse 27 64 19 45 refl) (inverse 27 448 22 365 refl)
        S.cover small h lifts (Third.short (Three.stabilize 8) h)

-- The full 3-primary subgroup of the eleventh stem, with the
-- generator and its triple tracked along the comparison maps.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; π-comm)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import ElevenPrimary public using (Root; roots; through)
open import ElevenGenerator public using (x; u)
open import NineWitness public using (order-nine)
import SpectrumCharts as Sections
import ElevenAtThree as E
import ElevenChart
import CubicBound

abstract
  upper : Bound 9 (fst ElevenChart.Large.group)
  upper = T.rec (isPropBound 9 _) (λ { (h , p) → ElevenCount.bound h p }) CubicBound.upper

module OnFive = ElevenGenerator.From upper order-nine
open OnFive public using (nonzero; triple; low; low-at-one)
module OnSeven = OnFive.Transfer (π'-comm 16 {A = S₊∙ 7}) (iterate 15 4 2)
  E.OnSeven.Power.equivalence (E.OnSeven.Power.computes 2)
module OnNine = OnFive.Transfer (π'-comm 18 {A = S₊∙ 9}) (iterate 15 4 4)
  E.OnNine.Power.equivalence (E.OnNine.Power.computes 2)
module OnEleven = OnFive.Transfer (π'-comm 20 {A = S₊∙ 11}) (iterate 15 4 6)
  E.OnEleven.Power.equivalence (E.OnEleven.Power.computes 2)

module Stable (k : ℕ) = OnFive.Transfer
  (π'-comm (k + 22) {A = S₊∙ (Stem.dimension 11 k)}) (E.Stable.f k)
  (E.Stable.Power.equivalence k) (E.Stable.Power.computes k 2)

module Spectrum (k : ℕ) = OnFive.Transfer {G = Sections.G 11 k}
  (π-comm 9) (E.Spectrum.f k) (E.Spectrum.Power.equivalence k) (E.Spectrum.Power.computes k 2)
