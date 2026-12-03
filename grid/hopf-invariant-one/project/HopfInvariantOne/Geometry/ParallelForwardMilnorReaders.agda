{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ParallelForwardMilnorReaders where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupHom≡; GroupEquiv→GroupHom; invGroupEquiv)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Form
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.ForwardMilnorHomologyReader as Reader
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.HomotopicPageMaps as Homotopic

module At (range : G.Cutoffs) (t s : ℕ) (actual dual : H.ShortComplex ℓ-zero)
  (chart : AbGroupEquiv (H.Construction.Homology actual) (H.Construction.Homology dual)) where
  private
    module B = Cobar.In.Cohomology range t s using (target; homology-equivalence)
    module S = H.ShortComplex dual using (Middle; Outgoing; outgoing)
    module P = H.ShortComplex B.target using (Incoming; Middle; incoming)
    module M = AbGroupStr (P.Middle .snd)
    module R = Bar.In range t using (B)
    module F = Form.At (R.B (suc s)) (R.B (suc (suc s))) Scalars using (form-equal)
    module K = AbGroupStr (Scalars .snd)
    double : (z : Scalars .fst) → z K.+ z ≡ K.0g
    double false = refl
    double true = refl
    two : (z : P.Middle .fst) → z M.+ z ≡ M.0g
    two z = F.form-equal (GroupHom≡ (funExt (λ x → double (z .fst .fst x))))
  module From (f g : H.ChainMap dual B.target) where
    private
      module Read (h : H.ChainMap dual B.target) = Reader.At.From range t s actual dual chart h using (read; read-computes)
      module L = Homotopic.At {C = dual} {D = B.target} f g using (module From)
    abstract
      equal : (back : AbGroupHom S.Middle P.Incoming) (next : AbGroupHom S.Outgoing P.Middle) →
        ((x : S.Middle .fst) → P.incoming .fst (back .fst x) M.+ next .fst (S.outgoing .fst x) ≡
          H.ChainMap.onMiddle f .fst x M.+ H.ChainMap.onMiddle g .fst x) → Read.read f ≡ Read.read g
      equal back next square = Read.read-computes f
        ∙ cong (λ u → compGroupHom (GroupEquiv→GroupHom chart)
            (compGroupHom u (GroupEquiv→GroupHom (invGroupEquiv B.homology-equivalence)))) (L.From.equality two back next square)
        ∙ sym (Read.read-computes g)
