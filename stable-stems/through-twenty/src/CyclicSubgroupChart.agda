{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicSubgroupChart where

-- For a chosen cyclic generator of order d r, its r-fold multiple
-- generates the kernel of d. No coprimality is required.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
import CyclicQuotient

module At {G : Group₀} (c : Comm G) (d r n : ℕ) (size : suc (suc d) · suc r ≡ suc n)
  (e : GroupEquiv (ℤGroup/ suc n) G) where
  m = suc (suc d)
  k = suc r
  module A = Chart n G e
  module B = Torsion G c m
  private
    scale = Torsion.scale G c k
    f : GroupHom G B.group
    fst f x = fst scale x , sym (multiply G x m k) ∙ cong (λ j → pos j ℤ[ G ]· x) size ∙ A.period x
    snd f = makeIsGroupHom λ x y → kerGroup≡ B.scale (IsGroupHom.pres· (snd scale) x y)
    module V = CyclicQuotient.By d r n size e f
      (λ { (v , t) → let h = A.divide (suc d) k size v t in T.∣ fst h , kerGroup≡ B.scale (snd h) ∣₁ })
      (λ x → kerGroup≡ B.scale (sym (multiply G x k m)
        ∙ cong (λ j → pos j ℤ[ G ]· x) (·-comm k m ∙ size) ∙ A.period x))
      (λ x h → T.∣ A.divide r m (·-comm k m ∙ size) x (cong fst h) ∣₁)

  chart : GroupEquiv (ℤGroup/ m) B.group
  chart = V.chart

  marked : fst (fst (fst chart) fone) ≡ pos k ℤ[ G ]· A.generator
  marked = cong fst V.marked
