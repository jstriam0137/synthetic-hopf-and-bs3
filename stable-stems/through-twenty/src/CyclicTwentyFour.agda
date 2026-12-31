{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicTwentyFour where

-- Normalize the doubles and their quotient map without selecting
-- an ambient generator. A chosen half of the involution gives a
-- C₄-axis. Together with a cubic marking it gives the C₁₂-axis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; inverse)
open import StemSeven.CoprimeSplit using (module On; product)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import DyadicPowers using (dyadic)
open import DyadicScale using (doubles)
import GroupFibreTranslation
import MarkedDyadicSubgroup as Axis
import CoprimeCyclic

module At {G : Group₀} (c : Comm G)
  (cyclic : T.∥ GroupEquiv (ℤGroup/ 24) G ∥₁)
  (w : fst G) (order : dyadic G 1 w ≡ GroupStr.1g (snd G))
  (live : ¬ (w ≡ GroupStr.1g (snd G))) where
  private module A = GroupStr (snd G)
  module D = Torsion G c 12 using (group; scale)
  module Involutions = Axis.At c 0 0 11 23 refl refl cyclic w order live

  private
    module Two = Torsion G c 2 using (scale)
    abstract
      period : (x : fst G) → pos 24 ℤ[ G ]· x ≡ A.1g
      period x = T.rec (A.is-set _ _) (λ e → Chart.period 23 G e x) cyclic

  twice : GroupHom G D.group
  fst twice x = fst Two.scale x , sym (multiply G x 12 2) ∙ period x
  snd twice = makeIsGroupHom λ x y → kerGroup≡ D.scale (IsGroupHom.pres· (snd Two.scale) x y)

  abstract
    onto : isSurjective twice
    onto (z , p) = T.map (λ e →
      let x , q = Chart.divide 23 G e 11 2 refl z p in x , kerGroup≡ D.scale q) cyclic

  module Half (h : fst G) (p : dyadic G 1 h ≡ w) where
    private
      abstract
        four : dyadic G 2 h ≡ A.1g
        four = cong (dyadic G 1) p ∙ order
        twelve : pos 12 ℤ[ G ]· h ≡ A.1g
        twelve = multiply G h 3 4 ∙ cong (pos 3 ℤ[ G ]·_) (sym (doubles G 2 h) ∙ four) ∙ rUnitℤ· G (pos 3)

    module Four = Axis.At c 1 2 5 23 refl refl cyclic h four (λ z → live (sym p ∙ z))
    module Roots = GroupFibreTranslation.Along Two.scale h using (module At; Fibre)
    Root = Roots.Fibre
    two : Root → Fin 2 ≃ Root
    two a = Roots.At.labelled a Involutions.chart
    abstract
      exists : T.∥ Root ∥₁
      exists = T.map (λ { (v , t) → v , cong fst t }) (onto (h , twelve))

      origin : (a : Root) → fst (fst (two a) fzero) ≡ fst a
      origin a = cong (A._· fst a) (cong fst (IsGroupHom.pres1 (snd Involutions.chart))) ∙ A.·IdL _

      other : (a : Root) → fst (fst (two a) fone) ≡ w A.· fst a
      other a = cong (A._· fst a) Involutions.marked

      fourth : (a : Root) → dyadic G 2 (fst a) ≡ w
      fourth (x , q) = cong (dyadic G 1) (doubles G 1 x ∙ q) ∙ p

    module With (three : GroupEquiv (ℤGroup/ 3) (Torsion.group G c 3)) where
      private
        module R = CoprimeCyclic.At 2 1 (inverse 4 3 3 2 refl) using (at-one; chart)
        module S = On.Split G c 4 3 (inverse 4 3 3 2 refl) using (equivalence)
        axes = compGroupEquiv (product Four.chart three) S.equivalence

      chart : GroupEquiv (ℤGroup/ 12) D.group
      chart = compGroupEquiv R.chart axes

      abstract
        marked : fst (fst (fst chart) fone) ≡ h A.· fst (fst (fst three) fone)
        marked = cong (λ z → fst (fst (fst axes) z)) R.at-one
          ∙ cong (A._· fst (fst (fst three) fone)) Four.marked
