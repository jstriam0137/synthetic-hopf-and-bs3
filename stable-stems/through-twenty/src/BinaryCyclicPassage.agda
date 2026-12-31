{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BinaryCyclicPassage where

-- Suppose X has exponent two and suspends into an extension
-- C → G → Z with C cyclic and Z of order two. Its image has at
-- most four elements. When it has more than two, it hits Z.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (¬_; yes; no; Discrete; EquivPresDiscrete)
import Cubical.Data.Unit
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StemThree.BoundTransfers using (image-precompose)
open import StemThree.GroupImageBound using (extension)
open import ThreeByThree using (send; Period)
import OrderTwoRigidity
import BinaryCyclicSubquotient as Cyc
import CyclicInvolutionMatch
open IsGroupHom

module Step {X G C Z : Group₀} (f : GroupHom X G) (q : GroupHom G Z) (i : GroupHom C G)
  (n : ℕ) (e : GroupEquiv (ℤGroup/ suc n) C) (z : GroupEquiv (ℤGroup/ 2) Z)
  (lift : (v : fst G) → isInKer q v → isInIm i v)
  (exp : (x : fst X) → Period 2 X x) where
  r = compGroupHom f q
  module Last = OrderTwoRigidity.With z
  private
    module A = GroupStr (snd X)
    module V = GroupStr (snd G)
    module D = GroupStr (snd C)
    module W = Chart n C e
    module L = Cyc.At n e
    restricted : GroupHom (kerGroup r) G
    fst restricted x = fst f (fst x)
    snd restricted = makeIsGroupHom (λ x y → pres· (snd f) (fst x) (fst y))
    two : (x : fst X) → Period 2 G (fst f x)
    two x = send {n = 2} f x (exp x)
    small : ImageBound 2 (fst r)
    small = image-precompose (λ x → x) (fst r) (Chart.bound 1 Z z)

  abstract
    bound : ImageBound 4 (fst f)
    bound = extension f r {m = 2} {n = 2} small
      (L.Line.bound i restricted (λ x → two (fst x)) (λ x → lift _ (snd x)))

    live : ¬ ImageBound 2 (fst f) → ¬ ((x : fst X) → isInKer r x)
    live big zero = big (L.Line.bound i f two (λ x → lift _ (zero x)))

    -- The fibre of the composite must contain a surviving element.
    survives : ¬ ImageBound 2 (fst f) → ¬ ((x : fst X) → isInKer r x → isInKer f x)
    survives big kill = big (extension f r {m = 2} {n = 1} small
      (λ _ v → T.∣ (λ _ → 0 , Cubical.Data.Unit.tt) ,
        (λ j k _ → kill _ (snd (v j)) ∙ sym (kill _ (snd (v k)))) ∣₁))

  -- An integral Hopf map vanishing on f and hitting all doubles
  -- forces the cyclic column to inject.
  module Detect (h : GroupHom G C)
    (zero : (x : fst X) → isInKer h (fst f x))
    (doubles : (a : fst C) → isInIm h (pos 2 ℤ[ C ]· a))
    (onto : isSurjective r) where
    private
      endo = compGroupHom i h
      module Z₀ = GroupStr (snd Z)
      abstract
        image : (v : fst G) → isInIm endo (fst h v)
        image v = T.rec T.squash₁ (λ { (x , t) → T.map
          (λ { (a , p) → a , cong (fst h) p ∙ pres· (snd h) v _
            ∙ cong (fst h v D.·_) (presinv (snd h) _ ∙ cong D.inv (zero x) ∙ pres1inv)
            ∙ D.·IdR _ })
          (lift (v V.· V.inv (fst f x)) (pres· (snd q) _ _
            ∙ cong (fst q v Z₀.·_) (presinv (snd q) _ ∙ cong Z₀.inv t) ∙ Z₀.·InvR _)) })
          (onto (fst q v))
          where
          pres1inv : D.inv D.1g ≡ D.1g
          pres1inv = sym (D.·IdL _) ∙ D.·InvR _

    abstract
      kernel : (a : fst C) → isInKer endo a → Period 2 C a
      kernel = L.kernel endo 2 (T.rec T.squash₁ (λ { (v , t) →
        subst (isInIm endo) t (image v) }) (doubles W.generator))

    module Even (m : ℕ) (size : 2 · m ≡ suc n) where
      private
        module U = CyclicInvolutionMatch.At n e m size
        decide : Discrete (fst C)
        decide = EquivPresDiscrete (fst e) discreteFin

        module At (a : fst C) (nz : ¬ (a ≡ D.1g)) (p : isInKer i a) where
          period : Period 2 C a
          period = kernel a (cong (fst h) p ∙ pres1 (snd h))

          collapse : (b : fst C) → isInKer endo b → isInKer i b
          collapse b t with decide b D.1g
          ... | yes z = cong (fst i) z ∙ pres1 (snd i)
          ... | no u = cong (fst i) (U.unique b a (kernel b t) period u nz) ∙ p

          dies : (x : fst X) → isInKer r x → isInKer f x
          dies x t = T.rec (V.is-set _ _) (λ { (b , w) →
            sym w ∙ collapse b (cong (fst h) w ∙ zero x) }) (lift _ t)

      abstract
        monic : ¬ ImageBound 2 (fst f) → isInjective i
        monic big a p with decide a D.1g
        ... | yes t = t
        ... | no u = Empty.rec (survives big (At.dies a u p))
