{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubleSuspensionBoundary where

-- For h : Y → ΩX the boundary on a composite with E²w is
-- precomposition by w. No suspension hypothesis on w is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import HopfInvariantOne.Geometry.FiberSequence using (module FiberSequence)
import StemSeven.EtaPre as P
import AdditiveAdjunction as A
import EtaAdjointBoundary as B

module With {m n : ℕ} (w : S₊∙ (suc m) →∙ S₊∙ (suc n)) (X : Pointed₀) where
  pre = P.With.At.by (suspMap m w) X
  post : π' (suc n) X → π' (suc m) X
  post = S.map (_∘∙ w)

  abstract
    commute : {Y : Pointed₀} (a : X →∙ Y) (x : π' (suc n) X) →
      S.map (_∘∙ w) (fst (π'∘∙Hom n a) x) ≡ fst (π'∘∙Hom m a) (post x)
    commute a = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂ (∘∙-assoc a u w)

module On {Y X : Pointed₀} (h : Y →∙ Ω X) where
  open B.On h public using (δ; module F; zero; exact)
  private
    module V = FiberSequence h
    module D = π'LES V.inclusion
    j = ≃∙map (invEquiv∙ V.fiber-loop-equiv)
    adj : (Z : Pointed₀) (n : ℕ) → GroupHom (π'Gr (suc n) Z) (π'Gr n (Ω Z))
    adj = λ Z n → GroupIso→GroupHom (A.On.At.adj Z n)
    twice : (n : ℕ) → GroupHom (π'Gr (suc (suc n)) X) (π'Gr n (Ω (Ω X)))
    twice n = compGroupHom (adj X (suc n)) (adj (Ω X) n)

  abstract
    natural : {m n : ℕ} (w : S₊∙ (suc m) →∙ S₊∙ (suc n))
      (x : π' (suc (suc (suc n))) X) →
      fst (δ m) (fst (With.pre w X) x) ≡ With.post w F.fib (fst (δ n) x)
    natural {m} {n} w x = cong (fst (D.fib→A m))
      (cong (fst (π'∘∙Hom m j))
        (cong (fst (adj (Ω X) m)) (B.With.down (suspMap m w) X x)
         ∙ B.With.down w (Ω X) (fst (adj X (suc n)) x))
       ∙ sym (With.commute w (Ω (Ω X)) j (fst (twice n) x)))
      ∙ sym (With.commute w D.fib {F.fib} (fst , refl) (fst (π'∘∙Hom n j) (fst (twice n) x)))
