{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenGenerator where

-- A cyclic nine-torsion group has no indivisible element killed by
-- three. This identifies every corrected cubic lift as a generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr)
open import Cubical.HITs.Sn using (S₊∙)
open import StableStems.Range using (module Stem)
import ElevenLower
import Cubical.Data.Empty as ⊥
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import ThreeByThree using (Period; send)
open import ElevenCubic using (A; indivisible)
open import ElevenPrimary using (Root; roots; through; nine)
open import ElevenChart using (Order; module Large; module Small)
import ElevenChart
import ThreeOnThree as Low
import RimThree
open import StemThree.CyclicPower using (module Generated)
open IsGroupHom

u : Root → fst (π'Gr 13 (S₊∙ 3))
u w = fst (fst (snd w))

x : Root → fst A
x w = fst (fst w)

module From (bound : Bound 9 (fst Large.group)) (order : T.∥ Order (Stem.G 11 0) ∥₁) where
  module C = ElevenChart.From bound order

  abstract
    triple : (w : Root) → ¬ Period 3 A (x w)
    triple w p = T.rec ⊥.isProp⊥ (λ e →
      let d = Chart.divide 8 Small.group e 2 3 refl (x w , nine w) (kerGroup≡ Small.scale p)
      in indivisible (fst w) (fst (fst d)) (cong fst (snd d))) C.chart

    nonzero : (w : Root) → ¬ (u w ≡ 1π' 14)
    nonzero w p = triple w (snd (snd w) ∙ cong (fst through) p ∙ pres1 (snd through))

  private
    module Bottom (w : Root) where
      y : fst Low.Small.group
      y = fst (snd w)
      module F = Generated Low.Small.group y 2 (kerGroup≡ Low.Small.scale (snd y))
      live : ¬ (fst F.hom (1 , tt) ≡ GroupStr.1g (snd Low.Small.group))
      live p = nonzero w (sym (GroupStr.·IdR (snd RimThree.D) (u w)) ∙ cong fst p)

  low : (w : Root) → GroupEquiv (ℤGroup/ 3) Low.Small.group
  low w = Low.Triple.For.chart tt (Bottom.F.hom w) (Bottom.live w) (Bottom.live w) Low.small

  low-at-one : (w : Root) → fst (fst (fst (low w)) (1 , tt)) ≡ u w
  low-at-one w = GroupStr.·IdR (snd RimThree.D) (u w)

  mark : Root → Order A
  mark w = x w , nine w , triple w

  chart : Root → GroupEquiv (ℤGroup/ 9) Small.group
  chart w = ElevenChart.Mark.chart 1 (mark w) C.small

  at-one : (w : Root) → fst (fst (fst (chart w)) (1 , tt)) ≡ x w
  at-one w = GroupStr.·IdR (snd A) (x w)

  at-three : (w : Root) → fst (fst (fst (chart w)) (3 , tt)) ≡ fst through (u w)
  at-three w = snd (snd w)

  module Transfer {G : Group₀} (c : Comm G) (f : GroupHom A G)
    (e : (k : ℕ) → GroupEquiv (Torsion.group A ElevenLower.comm (3 ^ k)) (Torsion.group G c (3 ^ k)))
    (computes : (y : fst Small.group) → fst (fst (fst (e 2)) y) ≡ fst f (fst y)) where
    module K = Torsion G c 9

    marked : Root → GroupEquiv (ℤGroup/ 9) K.group
    marked w = compGroupEquiv (chart w) (e 2)

    one : (w : Root) → fst (fst (fst (marked w)) (1 , tt)) ≡ fst f (x w)
    one w = computes (fst (fst (chart w)) (1 , tt)) ∙ cong (fst f) (at-one w)

    three : (w : Root) → fst (fst (fst (marked w)) (3 , tt)) ≡ fst f (fst through (u w))
    three w = computes (fst (fst (chart w)) (3 , tt)) ∙ cong (fst f) (at-three w)

    cyclic : T.∥ GroupEquiv (ℤGroup/ 9) K.group ∥₁
    cyclic = T.map marked roots

    abstract
      reduce : (k : ℕ) (y : fst G) → Period (3 ^ k) G y → Period 9 G y
      reduce k y p = cong fst (subst (Period 9 B.group) (secEq (fst (e k)) (y , p))
        (send (GroupEquiv→GroupHom (e k)) a (kerGroup≡ D.scale (C.reduce k (fst a) (snd a)))))
        where
        module B = Torsion G c (3 ^ k)
        module D = Torsion A ElevenLower.comm (3 ^ k)
        a : fst D.group
        a = invEq (fst (e k)) (y , p)
