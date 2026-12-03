{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorBarDualCohomology where

-- The actual direct-sum complex on nonempty squarefree words has
-- kernel/image cohomology freely indexed by natural count vectors.
-- Its basis classes retain their literal ordered atomic-word
-- representatives. This is a comparison of the two constructed
-- complexes, not an identification with a May page.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.ExteriorBarBasis as Basis

-- Keep the generic quotient comparison opaque before substituting the
-- large concrete free-module and direct-sum structures. The equation
-- on actual cycle representatives is proved in the same abstract block.
module Transfer {ℓ : Level} {S T : HC.ShortComplex ℓ}
  (f : HC.ChainMap S T)
  (middle : isEquiv (HC.ChainMap.onMiddle f .fst))
  (incoming : isSurjective (HC.ChainMap.onIncoming f))
  (outgoing : isInjective (HC.ChainMap.onOutgoing f)) where
  private
    module Source = HC.Construction S
    module Target = HC.Construction T
    module Induced = HC.Induced {source = S} {target = T} f

  abstract
    equivalence : AbGroupEquiv Source.Homology Target.Homology
    equivalence = Induced.homology-equivalence-from-middle-equiv middle incoming outgoing

    on-class : (x : Source.Cycles .fst)
      → equivalence .fst .fst (Source.class x) ≡ Target.class (Induced.onCycles x)
    on-class x = refl

module Construction (n : ℕ) where

  complex : (q : ℕ) → HC.ShortComplex ℓ-zero
  complex q .HC.ShortComplex.Incoming = Dual.Construction.At.Group n q
  complex q .HC.ShortComplex.Middle = Dual.Construction.At.Group n (suc q)
  complex q .HC.ShortComplex.Outgoing = Dual.Construction.At.Group n (suc (suc q))
  complex q .HC.ShortComplex.incoming = Dual.Construction.d n q
  complex q .HC.ShortComplex.outgoing = Dual.Construction.d n (suc q)
  complex q .HC.ShortComplex.square-zero = Dual.Construction.d-squared n q

  module Homology (q : ℕ) = HC.Construction (complex q)

  Cohomology : ℕ → AbGroup ℓ-zero
  Cohomology q = Homology.Homology q

  toHom : (q : ℕ) → HC.ChainMap (complex q) (Dual.Construction.D.complex n q)
  toHom q .HC.ChainMap.onIncoming = Dual.Construction.At.forward n q
  toHom q .HC.ChainMap.onMiddle = Dual.Construction.At.forward n (suc q)
  toHom q .HC.ChainMap.onOutgoing = Dual.Construction.At.forward n (suc (suc q))
  toHom q .HC.ChainMap.incoming-square = Dual.Construction.d-image n q
  toHom q .HC.ChainMap.outgoing-square = Dual.Construction.d-image n (suc q)

  module Comparison (q : ℕ) = Transfer {S = complex q} {T = Dual.Construction.D.complex n q} (toHom q)
    (Dual.Construction.At.equivalence n (suc q) .fst .snd)
    (isEquiv→isSurjection (Dual.Construction.At.equivalence n q .fst .snd))
    (isMono→isInjective (Dual.Construction.At.forward n (suc (suc q)))
      (λ {x} {y} p → Dual.Construction.At.forward-injective n (suc (suc q)) {x} {y} p))

  hom-equivalence : (q : ℕ) → AbGroupEquiv (Cohomology q) (Dual.Construction.D.Cohomology n q)
  hom-equivalence q = Comparison.equivalence q

  atomicClass : (q : ℕ) → Dual.Construction.W.Word n (suc q) → Cohomology q .fst
  atomicClass q w = Homology.class q
    (Dual.Construction.At.basis n (suc q) (Dual.Construction.W.factors n (suc q) w) .fst true , Dual.Construction.atomic-closed n (suc q) w)

  hom-on-atomic : (q : ℕ) (w : Dual.Construction.W.Word n (suc q))
    → hom-equivalence q .fst .fst (atomicClass q w) ≡ Dual.Construction.W.class n q w
  hom-on-atomic q w = Comparison.on-class q
    (Dual.Construction.At.basis n (suc q) (Dual.Construction.W.factors n (suc q) w) .fst true , Dual.Construction.atomic-closed n (suc q) w)
    ∙ cong (Dual.Construction.D.Homology.class n q)
    (Dual.Construction.D.Homology.cycle≡ n q (Dual.Construction.At.on-atomic-word n (suc q) w))

  module At (q : ℕ) where
    private module Count = Basis.Construction.At n q

    BasisGroup : AbGroup ℓ-zero
    BasisGroup = Count.Basis

    equivalence : AbGroupEquiv BasisGroup (Cohomology q)
    equivalence = compGroupEquiv Count.equivalence (invGroupEquiv (hom-equivalence q))

    on-word : (w : Dual.Construction.W.Word n (suc q))
      → equivalence .fst .fst
          (Count.basis (Basis.Construction.V.countIndex n (suc q) w) .fst true)
        ≡ atomicClass q w
    on-word w = cong (invEq (hom-equivalence q .fst))
      (Count.on-word w ∙ sym (hom-on-atomic q w))
      ∙ retEq (hom-equivalence q .fst) (atomicClass q w)

    on-basis : (a : Basis.Construction.V.Index n (suc q))
      → equivalence .fst .fst (Count.basis a .fst true)
        ≡ atomicClass q (Basis.Construction.V.representative n (suc q) a .fst)
    on-basis a = cong (λ b → equivalence .fst .fst (Count.basis b .fst true))
      (sym (Basis.Construction.V.represented-index n (suc q) a))
      ∙ on-word (Basis.Construction.V.representative n (suc q) a .fst)

    same-count-class : (v w : Dual.Construction.W.Word n (suc q))
      → Basis.Construction.V.countIndex n (suc q) v ≡ Basis.Construction.V.countIndex n (suc q) w
      → atomicClass q v ≡ atomicClass q w
    same-count-class v w same = sym (on-word v)
      ∙ cong (λ a → equivalence .fst .fst (Count.basis a .fst true)) same
      ∙ on-word w
