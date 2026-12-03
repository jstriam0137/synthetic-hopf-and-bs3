{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveLastFactorExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEquiv; equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_; ∸+; module PlusBis)
open import Cubical.Data.Nat.Order using (≤SumLeft)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteAxisExtension as Ext
import HopfInvariantOne.Geometry.ProjectiveExternalCupTensor as Tensor
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Serre.BorelEMMonomialValues as M

module At (A : Type₀) where
  X = A × RP.X
  H : ℕ → Type₀
  H = λ d → coHom d ℤ/2 X
  module C = R.At A RP.X using (cross)
  generator : ℕ → R.Class RP.X
  generator q = q , RP.gen q
  module D (d : ℕ) where
    module T = Tensor.At.In A d using (module O; module E; module J; module T; agrees)
    module J = T.J using (p; q; degree; Labels; at; located)
    module E = T.E using (basic; reads; on; off)
    module O = T.O using (coefficient; kunneth)
    private
      on : ∀ i x → O.coefficient i .fst (E.basic i x) ≡ x
      on i x = funExt⁻ (E.reads T.T.mapping i x) i ∙ E.on i x
      off : (i j : J.Labels) → (i ≡ j → ⊥) → (x : coHom (J.p i) ℤ/2 A) → O.coefficient j .fst (E.basic i x) ≡ AbGroupStr.0g (coHomGr (J.p j) ℤ/2 A .snd)
      off i j ne x = funExt⁻ (E.reads T.T.mapping i x) j ∙ E.off i j ne x
    module Axis = Ext.At (suc d) (coHomGr d ℤ/2 X) (λ i → coHomGr (J.p i) ℤ/2 A) O.coefficient E.basic on off
    module U = Axis.Unique (λ x y h → isoFunInjective (equivToIso (invEquiv (O.kunneth .fst))) x y (funExt h))
    module In (rows : ℕ → R.Read A) = Axis.To Scalars (λ i → rows (J.q i) (J.p i))
    abstract
      axis : (j : J.Labels) (u : coHom (J.p j) ℤ/2 A) → C.cross (J.p j , u) (generator (J.q j)) ≡ (d , E.basic j u)
      axis j u = M.At.convert X _ _ ∙ cong (p + q ,_) (sym (Tensor.At.C.cupH⁺-source A p q _ _))
        ∙ ΣPathP (e , subst-filler H e (Tensor.At.cross A p q u)) ∙ cong (d ,_) (T.agrees j e u)
        where
        p q : ℕ
        p = J.p j
        q = J.q j
        e : p + q ≡ d
        e = sym (PlusBis.+'≡+ p q) ∙ J.degree j
      unique : (f g : AbGroupHom (coHomGr d ℤ/2 X) Scalars) → (∀ j u → f .fst (E.basic j u) ≡ g .fst (E.basic j u)) →
        ∀ x → f .fst x ≡ g .fst x
      unique = U.agree Scalars

  extend : (ℕ → R.Read A) → R.Read X
  extend rows d = D.In.extend d rows
  module With (rows : ℕ → R.Read A) where
    abstract
      at-axis : (d : ℕ) (i : D.J.Labels d) (x : coHom (D.J.p d i) ℤ/2 A) →
        R.read X (extend rows) (C.cross (D.J.p d i , x) (generator (D.J.q d i))) ≡ rows (D.J.q d i) (D.J.p d i) .fst x
      at-axis d i x = cong (R.read X (extend rows)) (D.axis d i x) ∙ D.In.on d rows i x
      evaluates : (x : R.Class A) (q : ℕ) → R.read X (extend rows) (C.cross x (generator q)) ≡ R.read A (rows q) x
      evaluates (p , x) q = subst2 Law pe qe (at-axis d j) x
        where
        d : ℕ
        d = p + q
        j : D.J.Labels d
        j = D.J.at d p (≤SumLeft {n = p} {k = q})
        pe : D.J.p d j ≡ p
        pe = D.J.located d p (≤SumLeft {n = p} {k = q})
        qe : D.J.q d j ≡ q
        qe = cong (d ∸_) pe ∙ ∸+ q p
        Law : ℕ → ℕ → Type₀
        Law a b = (u : coHom a ℤ/2 A) → R.read X (extend rows) (C.cross (a , u) (generator b)) ≡ rows b a .fst u
