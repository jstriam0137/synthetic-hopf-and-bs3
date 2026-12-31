{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PrimaryRange where

-- Read a binary tower estimate at any stable sphere. No finite
-- generation assumption on the stem or its predecessors is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom; makeIsGroupHom; isPropIsInKer)
open import StableStems.Range using (module Stem)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound; image-via)
open import DyadicPowers using (size; dyadic; natural)
open import TowerEstimate using (Separated)
open import TowerPrimary using (Reduced; transport-reduced)
open import SeparatedQuotients using (bounded)
open import ReadPrimary using (Primary)
import TowerPrimary
import ReadPrimary
import BoundedPrimary

Estimate : Group₀ → ℕ → Type₁
Estimate A r = {G : Group₀} (f : GroupHom A G) → Separated f → ImageBound (size r) (fst f)

abstract
  along : {U X : Group₀} (e : GroupEquiv U X) (r : ℕ) → Estimate X r → Estimate U r
  along {U} {X} e r h {G} f d = image-via (fst f) (fst g)
    (λ x → T.∣ fst (fst e) x , cong (fst f) (retEq (fst e) x) ∣₁)
    (h g (λ j → d (compGroupHom j back)))
    where
    back : GroupHom X U
    back = GroupEquiv→GroupHom (invGroupEquiv e)
    g : GroupHom X G
    g = compGroupHom back f

module From (s k r : ℕ) (upper : Estimate (Stem.G s k) r) where
  A = Stem.G s 0
  W = Group→AbGroup A (π'-comm (s + s) {A = S₊∙ (2 + s)})
  module Test = BoundedPrimary.For W r using (module Bounded; D; K; L; Q; exponent; mul; q)
  open Test public using (K; L; D; Q)

  estimate : Estimate A r
  estimate = along (Stem.stabilize s k) r upper
  module B = Test.Bounded (estimate Test.q (bounded (suc r) Test.q Test.exponent))
    using (module WithCancellation; halves; quotient)
  open B public using (quotient; halves)

  module Complete (h : Reduced (Stem.G s k)) where
    module Result = B.WithCancellation
      (TowerPrimary.At.cancel W r (transport-reduced (Stem.stabilize s k) h) halves)
      using (bound; comparison; no-torsion; splitting; torsion; twice)
    open Result public using (bound; comparison; splitting; twice; no-torsion; torsion)
    private
      module J = GroupStr (snd L)
      module H = GroupStr (snd K)

    exponent : (x : fst K) → dyadic K r x ≡ H.1g
    exponent x = Σ≡Prop (isPropIsInKer (Test.mul r)) (natural incl r x ∙ snd x)
      where
      incl : GroupHom K A
      incl = fst , makeIsGroupHom (λ _ _ → refl)

    odd : (k : ℕ) (y : fst L) → dyadic L k y ≡ J.1g → y ≡ J.1g
    odd k y p = Σ≡Prop (λ _ → T.squash₁)
      (no-torsion k (fst y) (snd y) (sym (natural incl k y) ∙ cong fst p))
      where
      incl : GroupHom L A
      incl = fst , makeIsGroupHom (λ _ _ → refl)

    module Along {X : Group₀} (e : GroupEquiv A X) where
      module R = ReadPrimary.Along K L A splitting r exponent odd e
      open R public using (chart; binary; complement; put; vanishes; read; detects)

      primary-bound : Bound (size r) (Σ[ x ∈ fst X ] Primary X x)
      primary-bound = R.bound bound

    module Sphere (j : ℕ) = Along (Stem.stabilize s j)
