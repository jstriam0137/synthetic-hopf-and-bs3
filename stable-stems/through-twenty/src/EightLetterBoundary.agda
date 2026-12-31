{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterBoundary where

-- In degree 23 the corrected fibre comparison is again
-- injective. This recovers the full Whitehead column at S⁸.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Int.Base
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import SevenFibreHopf using (module Adj)
open import EightLetterComparison using (James; Agreement; extension)
open import EightLetterFibre using (X)
import EightLetterPassage
import EightLetterFibre
import HopfKernel.Brunerie
import StemSeven.EtaPre as Pre
import StemSeven.TorsionTransfer
import EtaAdjointBoundary as B
open IsGroupHom
open S using (∣_∣₂)

private module W = HopfKernel.Brunerie.Critical 6
A = π'Gr 22 X
E = suspMapπ'Hom {A = X} 22
P = π'∘∙Hom 22 W.w
module V = GroupStr (snd A)
private
  module R = Stem 8
  suspend-three = compGroupEquiv (R.step 4) (compGroupEquiv (R.step 5) (R.step 6))

module On (h : James) (p : Agreement h) where
  open EightLetterFibre.On h p hiding (include; kernel)
  private module C = EightLetterPassage.Over h p
  include = C.high
  private module D = B.On {X = S₊∙ 17} h
  private
    module L = Adj X
    s = ∣ idfun∙ (S₊∙ 17) ∣₂
    y = fst (D.δ 14) s

    abstract
      square : (n : ℕ) (u : fst (π'Gr n X)) →
        fst (suspMapπ'Hom {A = X} n) u ≡ fst (L.up n) (fst (F.fib→A n) (fst (G.A→B n) u))
      square n = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong ∣_∣₂ (bot□ {A = X} n u)
        ∙ cong (fst (L.up n)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      multiple : T.∥ Σ[ z ∈ Cubical.Data.Int.Base.ℤ ] fst (G.A→B 14) (z ℤ[ W.G ]· W.square) ≡ y ∥₁
      multiple = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (z , a) → z , cong (fst (G.A→B 14)) a ∙ t })
        (W.kernel→multiple v (square 14 v ∙ cong (fst (L.up 14))
          (cong (fst (F.fib→A 14)) t ∙ D.zero 14 s) ∙ pres1 (snd (L.up 14)))) })
        (G.Ker-B→fib⊂Im-A→B 13 y (isContr→isProp fourteen _ _))

      generators : (w : R.Representative 4) → isInIm (compGroupHom P include)
        (fst (D.δ 22) (fst (fst suspend-three) ∣ w ∣₂))
      generators w = T.map (λ { (z , t) →
        let x = ∣ suspMap 21 w ∣₂
            g = Pre.With.At.by w X
        in z ℤ[ R.G 5 ]· x , homPresℤ· (compGroupHom P include) x z
          ∙ cong (z ℤ[ π'Gr 22 F.fib ]·_) (Pre.With.commute w j W.square)
          ∙ sym (homPresℤ· (Pre.With.At.by w F.fib) (fst (G.A→B 14) W.square) z)
          ∙ cong (fst (Pre.With.At.by w F.fib)) (sym (homPresℤ· (G.A→B 14) W.square z) ∙ t)
          ∙ sym (D.natural w s)
          ∙ cong (fst (D.δ 22)) (cong ∣_∣₂ (∘∙-idʳ (suspMap 23 (suspMap 22 (suspMap 21 w))))) }) multiple

      covers : (x : fst (R.G 7)) → isInIm (compGroupHom P include) (fst (D.δ 22) x)
      covers x = subst (λ u → isInIm (compGroupHom P include) (fst (D.δ 22) u))
        (secEq (fst suspend-three) x) (S.elim {B = λ z → isInIm (compGroupHom P include)
          (fst (D.δ 22) (fst (fst suspend-three) z))} (λ _ → isProp→isSet T.squash₁)
          generators (invEq (fst suspend-three) x))

      along : (a : fst A) → isInKer E a → isInIm (compGroupHom P include) (fst include a)
      along a r = T.rec T.squash₁ (λ { (x , t) →
        subst (isInIm (compGroupHom P include)) t (covers x) })
        (D.exact 22 (fst include a) (sym (Iso.ret (fst (L.adj 22)) (fst (F.fib→A 22) (fst include a)))
          ∙ cong (fst (L.down 22)) (sym (square 22 a) ∙ r) ∙ pres1 (snd (L.down 22))))

  abstract
    kernel : (x : fst A) → isInKer E x → isInIm P x
    kernel x t = T.map (λ { (v , q) → v , isInjective→isMono include C.inj q }) (along x t)

abstract
  kernel : (x : fst A) → isInKer E x → isInIm P x
  kernel x t = T.rec T.squash₁ (λ { (h , p) → On.kernel h p x t }) extension
