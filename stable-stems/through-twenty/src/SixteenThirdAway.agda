{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenThirdAway where

-- For every coefficient modulus invertible on 2, 3 and 5, all
-- incidence pairs except possibly the seventh disappear. That pair
-- has a gap in both required degrees. The top comparison is only
-- surjective, which suffices to descend divisibility.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedId; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StemSeven.TorsionTransfer using (Inverse; inverse; compose)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StemSeven.MooreJamesCell using (R)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import PrimeCofibreTransfer using (Comparison)
open import MooreUnitLayers using (Trivial)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
open import DivisibleExtension using (quotient)
open import FourteenThirdCircle using (module On)
open import SixteenThirdFinite using (G; exponent)
import CircleReadback
import MooreCyclic
import NineIncidence as Nine
import BoundedDivision
import DivisibleComparison

private
  module A = MooreCyclic.Model 11 7
  module B = A.At 14 (8 , refl) (7 , refl) (8 , refl) (7 , refl)
  module C = A.At 15 (7 , refl) (6 , refl) (7 , refl) (6 , refl) using (G; b; cover)

  abstract
    seventeen : isContr (fst B.G)
    seventeen = 1π' 17 , λ x → T.rec (S.squash₂ _ _) (λ { (v , t) →
       sym (IsGroupHom.pres1 (snd B.b)) ∙ cong (fst B.b) (isContr→isProp (fourth-stem 7) _ v) ∙ t })
       (B.cover 24 (inverse 7 24 5 17 refl) (Chart.period 23 _ (third-stem 8)) x)

    eighteen : isContr (fst C.G)
    eighteen = 1π' 18 , λ x → T.rec (S.squash₂ _ _) (λ { (v , t) →
       sym (IsGroupHom.pres1 (snd C.b)) ∙ cong (fst C.b) (isContr→isProp (fifth-stem 6) _ v) ∙ t })
       (C.cover 1 (inverse 7 1 1 0 refl) (λ _ → isContr→isProp (fourth-stem 7) _ _) x)

module At (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) where
  private
    module Model (s : Nine.Model) where
      module J = On s
      open J.Seven using (X; U; f; conn; support)
      Last : Pointed₀
      Last = R , J.read (pt U)
      into : U →∙ Last
      into = J.read , refl
      e = CircleReadback.On.equivalence 14 Last (idfun _) isConnectedId
      Supported = Σ[ q ∈ (typ X → typ A.Y) ] Comparison p q

      abstract
        small : Trivial p J.A₆.B
        small = J.B₆.erase p (compose {m = 2} {n = 3} u v) (J.B₅.erase p w
          (J.At.first p u v (compose {m = 2} {n = 2} u u)))

        change : Comparison p f
        change = J.At.last p (compose {m = 2} {n = 4} u (compose {m = 2} {n = 2} u u))
          (compose {m = 3} {n = 3} v v)

        stage : Divisible p (π'Gr 17 U)
        stage x = T.rec {A = Supported} T.squash₁ (λ { (q , a) →
          DivisibleComparison.From.target 13 p {A = A.Y} {X = X} {B = U}
            support J.A₇.next (isConnectedSubtr 3 1 J.A₉.next) q a
            (f , refl) conn change seventeen eighteen x }) (J.B₇.retain p small)

        read : Divisible p G
        read = quotient p (GroupEquiv→GroupHom e) (λ x → T.∣ invEq (fst e) x , secEq (fst e) x ∣₁)
          (quotient p (π'∘∙Hom 17 into) (post-surjective 17 into J.connected) stage)

  abstract
    divide : Divisible p G
    divide x = T.rec T.squash₁ (λ s → Model.read s x) Nine.stages

    free : Free p G
    free x t = T.rec (S.squash₂ _ _) (λ { (d , k) → BoundedDivision.On.cancel p G divide d k x t }) exponent
