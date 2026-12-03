{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ForwardMilnorReaderInjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq; invEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.LocalHomotopyComparison as Local
import HopfInvariantOne.Algebra.OneSidedHomologyReader as One
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Gr
import HopfInvariantOne.Geometry.ForwardMilnorHomologyReader as Read

private
  mono : {A B : AbGroup ℓ-zero} (e : AbGroupEquiv A B) → isInjective (GroupEquiv→GroupHom e)
  mono e x p = sym (retEq (e .fst) x) ∙ cong (invEq (e .fst)) (p ∙ sym (IsGroupHom.pres1 (e .snd))) ∙ retEq (e .fst) _
  compose : {A B C : AbGroup ℓ-zero} (f : AbGroupHom A B) (g : AbGroupHom B C) →
    isInjective f → isInjective g → isInjective (compGroupHom f g)
  compose f g i j x p = i x (j (f .fst x) p)

module At (range : Gr.Cutoffs) (t s : ℕ) (R S : H.ShortComplex ℓ-zero)
  (chart : AbGroupEquiv (H.Construction.Homology R) (H.Construction.Homology S))
  (forward : H.ChainMap S (Cobar.In.Cohomology.target range t s)) where
  private
    module D = Read.At.From range t s R S chart forward using (read; read-computes)
    module B = Cobar.In.Cohomology range t s using (target; homology-equivalence)
    module I = H.ShortComplex S
    module T = H.ShortComplex B.target
    module M = AbGroupStr (I.Middle .snd)
    module F = H.Induced {source = S} {target = B.target} forward using (onHomologyHom)
  module With (low : AbGroupHom T.Incoming I.Incoming) (mid : AbGroupHom T.Middle I.Middle)
    (commutes : (z : T.Incoming .fst) → I.incoming .fst (low .fst z) ≡ mid .fst (T.incoming .fst z))
    (two : (x : I.Middle .fst) → x M.+ x ≡ M.0g)
    (H₁ : Local.Law.Contraction S (λ x → mid .fst (H.ChainMap.onMiddle forward .fst x))) where
    private
      module O = One.At.With {S = S} {T = B.target} forward low mid commutes two H₁ using (injective)
      e = invGroupEquiv B.homology-equivalence
    abstract
      injective : isInjective D.read
      injective = subst isInjective (sym D.read-computes)
        (compose (GroupEquiv→GroupHom chart) (compGroupHom F.onHomologyHom (GroupEquiv→GroupHom e))
          (mono chart) (compose F.onHomologyHom (GroupEquiv→GroupHom e) O.injective (mono e)))
