{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterKernel where

-- One degree beyond the usual first-James comparison, the
-- suspension kernel at S⁸ lies in the Whitehead image after ×3.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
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
import EightLetterFibre
import HopfKernel.Brunerie
import StemSeven.EtaPre as Pre
import StemSeven.TorsionTransfer
import EtaAdjointBoundary as B
open IsGroupHom
open S using (∣_∣₂)

module W = HopfKernel.Brunerie.Critical 6
A = π'Gr 21 X
E = suspMapπ'Hom {A = X} 21
P = π'∘∙Hom 21 W.w
module V = GroupStr (snd A)
private
  module R = Stem 7
  suspend-three = compGroupEquiv (R.step 5) (compGroupEquiv (R.step 6) (R.step 7))

module On (h : James) (p : Agreement h) where
  open EightLetterFibre.On h p
  module D = B.On {X = S₊∙ 17} h
  private
    module L = Adj X
    module U = GroupStr (snd (π'Gr 21 F.fib))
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

      generators : (w : R.Representative 5) → isInIm (compGroupHom P include)
        (fst (D.δ 21) (fst (fst suspend-three) ∣ w ∣₂))
      generators w = T.map (λ { (z , t) →
        let x = ∣ suspMap 20 w ∣₂
            g = Pre.With.At.by w X
        in z ℤ[ R.G 6 ]· x , homPresℤ· (compGroupHom P include) x z
          ∙ cong (z ℤ[ π'Gr 21 F.fib ]·_) (Pre.With.commute w j W.square)
          ∙ sym (homPresℤ· (Pre.With.At.by w F.fib) (fst (G.A→B 14) W.square) z)
          ∙ cong (fst (Pre.With.At.by w F.fib)) (sym (homPresℤ· (G.A→B 14) W.square z) ∙ t)
          ∙ sym (D.natural w s)
          ∙ cong (fst (D.δ 21)) (cong ∣_∣₂ (∘∙-idʳ (suspMap 22 (suspMap 21 (suspMap 20 w))))) }) multiple

      covers : (x : fst (R.G 8)) → isInIm (compGroupHom P include) (fst (D.δ 21) x)
      covers x = subst (λ u → isInIm (compGroupHom P include) (fst (D.δ 21) u))
        (secEq (fst suspend-three) x) (S.elim {B = λ z → isInIm (compGroupHom P include)
          (fst (D.δ 21) (fst (fst suspend-three) z))} (λ _ → isProp→isSet T.squash₁)
          generators (invEq (fst suspend-three) x))

      along : (a : fst A) → isInKer E a → isInIm (compGroupHom P include) (fst include a)
      along a r = T.rec T.squash₁ (λ { (x , t) →
        subst (isInIm (compGroupHom P include)) t (covers x) })
        (D.exact 21 (fst include a) (sym (Iso.ret (fst (L.adj 21)) (fst (F.fib→A 21) (fst include a)))
          ∙ cong (fst (L.down 21)) (sym (square 21 a) ∙ r) ∙ pres1 (snd (L.down 21))))

      cancel : (x y : fst A) → fst include x ≡ fst include y → pos 3 ℤ[ A ]· x ≡ pos 3 ℤ[ A ]· y
      cancel x y t = let a = x V.· V.inv y in
        sym (cong (pos 3 ℤ[ A ]·_) (sym (V.·Assoc x (V.inv y) y) ∙ cong (x V.·_) (V.·InvL y)
          ∙ V.·IdR x)) ∙ distribute a y ∙ cong (V._· (pos 3 ℤ[ A ]· y))
          (kernel a (pres· (snd include) _ _ ∙ cong₂ U._·_ t (presinv (snd include) _) ∙ U.·InvR _))
          ∙ V.·IdL _
        where
        distribute : (a b : fst A) → pos 3 ℤ[ A ]· (a V.· b) ≡
          ((pos 3 ℤ[ A ]· a) V.· (pos 3 ℤ[ A ]· b))
        distribute = pres· (snd (StemSeven.TorsionTransfer.Torsion.scale A
          (Cubical.Homotopy.Group.Base.π'-comm 20 {A = X}) 3))

  abstract
    preimage : (x : fst A) → isInKer E x → isInIm (compGroupHom P include) (fst include x)
    preimage = along

    lift-three : (x : fst A) → isInKer E x → isInIm P (pos 3 ℤ[ A ]· x)
    lift-three x r = T.map (λ { (v , t) → pos 3 ℤ[ R.G 6 ]· v ,
      homPresℤ· P v (pos 3) ∙ cancel (fst P v) x t }) (along x r)

abstract
  triples : (x : fst A) → isInKer E x → isInIm P (pos 3 ℤ[ A ]· x)
  triples x r = T.rec T.squash₁ (λ { (h , p) → On.lift-three h p x r }) extension
