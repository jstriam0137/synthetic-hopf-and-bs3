{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Comparison.Homology where

-- Local homology comparison for actual short chain complexes.  These
-- are the cycle/boundary chases used by A_r and B_r in audit C.3.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (_/Im_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.KernelImage as KI
import HopfInvariantOne.Comparison.QuotientImage as QI

record ShortComplex (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    Incoming Middle Outgoing : AbGroup ℓ
    incoming : AbGroupHom Incoming Middle
    outgoing : AbGroupHom Middle Outgoing
    square-zero : (a : Incoming .fst)
      → outgoing .fst (incoming .fst a) ≡ AbGroupStr.0g (Outgoing .snd)

module Construction {ℓ : Level} (complex : ShortComplex ℓ) where
  open ShortComplex complex
  module Mg = AbGroupStr (Middle .snd)

  Cycles : AbGroup ℓ
  Cycles = Group→AbGroup (kerGroup outgoing)
    (λ x y → kerGroup≡ outgoing (Mg.+Comm (x .fst) (y .fst)))

  module Zg = AbGroupStr (Cycles .snd)

  cycle≡ : {x y : Cycles .fst} → x .fst ≡ y .fst → x ≡ y
  cycle≡ = kerGroup≡ outgoing

  boundaryHom : AbGroupHom Incoming Cycles
  boundaryHom .fst a = incoming .fst a , square-zero a
  boundaryHom .snd = makeIsGroupHom
    (λ a b → cycle≡ (IsGroupHom.pres· (incoming .snd) a b))

  Homology : AbGroup ℓ
  Homology = Cycles /Im boundaryHom

  module Hg = AbGroupStr (Homology .snd)
  module Quotient = QI.ImageQuotient Incoming Cycles boundaryHom

  open Quotient public using
    (class; Relation; class-zero→image; image→class-zero; classHom;
     class-surjective)

record ChainMap {ℓ : Level} (source target : ShortComplex ℓ) : Type ℓ where
  private
    module S = ShortComplex source
    module T = ShortComplex target
  field
    onIncoming : AbGroupHom S.Incoming T.Incoming
    onMiddle : AbGroupHom S.Middle T.Middle
    onOutgoing : AbGroupHom S.Outgoing T.Outgoing
    incoming-square : (a : S.Incoming .fst)
      → onMiddle .fst (S.incoming .fst a)
        ≡ T.incoming .fst (onIncoming .fst a)
    outgoing-square : (b : S.Middle .fst)
      → onOutgoing .fst (S.outgoing .fst b)
        ≡ T.outgoing .fst (onMiddle .fst b)

module Induced {ℓ : Level} {source target : ShortComplex ℓ}
  (morphism : ChainMap source target) where
  private
    module S = ShortComplex source
    module T = ShortComplex target
    module A = Construction source
    module B = Construction target
  open ChainMap morphism

  module CycleSquare = KI.Square S.Middle S.Outgoing T.Middle T.Outgoing
    S.outgoing T.outgoing onMiddle onOutgoing outgoing-square

  onCycles : A.Cycles .fst → B.Cycles .fst
  onCycles = CycleSquare.kernel-map

  onCyclesHom : AbGroupHom A.Cycles B.Cycles
  onCyclesHom = CycleSquare.kernel-hom

  boundary-natural : (a : S.Incoming .fst)
    → B.boundaryHom .fst (onIncoming .fst a)
      ≡ onCycles (A.boundaryHom .fst a)
  boundary-natural a = B.cycle≡ (sym (incoming-square a))

  private
    onCycles-minus : (x y : A.Cycles .fst)
      → onCycles (x A.Zg.- y) ≡ onCycles x B.Zg.- onCycles y
    onCycles-minus x y = IsGroupHom.pres· (onCyclesHom .snd) x (A.Zg.- y)
      ∙ cong (B.Zg._+_ (onCycles x))
        (IsGroupHom.presinv (onCyclesHom .snd) y)

  preserves-relation : (x y : A.Cycles .fst)
    → A.Relation x y → B.Relation (onCycles x) (onCycles y)
  preserves-relation x y = PT.map λ (a , da) → onIncoming .fst a ,
    boundary-natural a ∙ cong onCycles da ∙ onCycles-minus x y

  onHomology : A.Homology .fst → B.Homology .fst
  onHomology = SQ.rec B.Hg.is-set (λ x → B.class (onCycles x))
    (λ x y rel → SQ.eq/ (onCycles x) (onCycles y)
      (preserves-relation x y rel))

  onHomology-additive : (x y : A.Homology .fst)
    → onHomology (x A.Hg.+ y) ≡ onHomology x B.Hg.+ onHomology y
  onHomology-additive = SQ.elimProp2 (λ _ _ → B.Hg.is-set _ _)
    (λ x y → cong B.class (IsGroupHom.pres· (onCyclesHom .snd) x y))

  onHomologyHom : AbGroupHom A.Homology B.Homology
  onHomologyHom = onHomology , makeIsGroupHom onHomology-additive

  -- The B_r argument: injectivity in the middle and surjectivity on
  -- incoming representatives suffice.  No hypothesis on onOutgoing
  -- and no arbitrary choice of representatives is needed.
  homology-injective : isInjective onMiddle → isSurjective onIncoming
    → isInjective onHomologyHom
  homology-injective middle-injective incoming-surjective =
    SQ.elimProp (λ _ → isPropΠ (λ _ → A.Hg.is-set _ _)) on-cycle
    where
    on-cycle : (x : A.Cycles .fst)
      → B.class (onCycles x) ≡ B.Hg.0g → A.class x ≡ A.Hg.0g
    on-cycle x zero = PT.rec (A.Hg.is-set _ _) lift-boundary
      (B.class-zero→image (onCycles x) zero)
      where
      lift-boundary : Σ[ a′ ∈ T.Incoming .fst ]
        B.boundaryHom .fst a′ ≡ onCycles x
        → A.class x ≡ A.Hg.0g
      lift-boundary (a′ , da′) = PT.rec (A.Hg.is-set _ _) lift-incoming
        (incoming-surjective a′)
        where
        lift-incoming : Σ[ a ∈ S.Incoming .fst ] onIncoming .fst a ≡ a′
          → A.class x ≡ A.Hg.0g
        lift-incoming (a , fa) = A.image→class-zero x
          PT.∣ a , A.cycle≡ (isInjective→isMono onMiddle middle-injective
            (incoming-square a ∙ cong (T.incoming .fst) fa ∙ cong fst da′)) ∣₁

  -- Cycle lifting: a middle representative lifts a target cycle when
  -- the outgoing vertical map is injective. Passing to classes needs
  -- no assumption at all on the incoming vertical map.
  homology-surjective : isSurjective onMiddle → isInjective onOutgoing
    → isSurjective onHomologyHom
  homology-surjective middle-surjective outgoing-injective =
    SQ.elimProp (λ _ → PT.squash₁)
      (λ x′ → PT.map (λ (x , fx) → A.class x , cong B.class fx)
        (CycleSquare.kernel-surjective middle-surjective outgoing-injective x′))

  -- The A_r argument combines the two preceding independent chases.
  homology-equivalence : isInjective onMiddle → isSurjective onMiddle
    → isSurjective onIncoming → isInjective onOutgoing
    → AbGroupEquiv A.Homology B.Homology
  homology-equivalence middle-injective middle-surjective
    incoming-surjective outgoing-injective = BijectionIsoToGroupEquiv
      (bijIso onHomologyHom
        (homology-injective middle-injective incoming-surjective)
        (homology-surjective middle-surjective outgoing-injective))

  homology-equivalence-from-middle-equiv : isEquiv (onMiddle .fst)
    → isSurjective onIncoming → isInjective onOutgoing
    → AbGroupEquiv A.Homology B.Homology
  homology-equivalence-from-middle-equiv middle-equiv =
    homology-equivalence
      (isMono→isInjective onMiddle
        (λ {x} {y} p → sym (retEq middle-equivalence x)
          ∙ cong (invEq middle-equivalence) p ∙ retEq middle-equivalence y))
      (isEquiv→isSurjection middle-equiv)
    where
    middle-equivalence : S.Middle .fst ≃ T.Middle .fst
    middle-equivalence = onMiddle .fst , middle-equiv
