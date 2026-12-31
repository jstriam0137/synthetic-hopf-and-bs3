{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module AdjointWhiteheadImage where

-- The boundary of a triply suspended class is a multiple of
-- its first suspension followed by the Whitehead square.
-- Surjectivity onto the comparison fibre at the bottom suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import SuspensionComposition using (iterate)
import HopfKernel.Brunerie
import StemSeven.EtaPre as Pre
import EtaAdjointBoundary as Boundary
import LoopHopf
open IsGroupHom
open S using (∣_∣₂)

module At (r : ℕ) where
  module W = HopfKernel.Brunerie.Critical r
  open W using (X; n)
  k = r + suc r
  D = S₊∙ (suc n)
  Y = S₊∙ (suc (suc n))
  Z = S₊∙ (suc (suc (suc n)))
  module L = LoopHopf.Between X Y

  module On (h : L.James) (j : X →∙ π'LES.fib h)
    (triangle : (x : typ X) → fst (fst j x) ≡ fst L.σ x)
    (onto : isSurjective (π'∘∙Hom n j)) where
    module F = π'LES h
    module G = π'LES j
    module B = Boundary.On {X = Z} h
    private
      module Base = L.With h j triangle n
      s = ∣ idfun∙ Z ∣₂
      y = fst (B.δ n) s
      abstract
        multiple : T.∥ Σ[ z ∈ ℤ ] fst (G.A→B n) (z ℤ[ W.G ]· W.square) ≡ y ∥₁
        multiple = T.rec T.squash₁ (λ { (v , t) → T.map
          (λ { (z , a) → z , cong (fst (G.A→B n)) a ∙ t })
          (W.kernel→multiple v (Base.square v ∙ cong (fst (L.Source.up n))
            (cong (fst (F.fib→A n)) t ∙ B.zero n s) ∙ pres1 (snd (L.Source.up n)))) }) (onto y)

    module Degree (m : ℕ) (triple : isSurjective (iterate m k 3)) where
      b = suc m
      module H = L.With h j triangle b
      P = π'∘∙Hom b W.w
      pair = compGroupHom P H.include

      private
        abstract
          lifted : (w : S₊∙ b →∙ S₊∙ n) → isInIm pair (fst (B.δ b) (fst (iterate m k 3) ∣ w ∣₂))
          lifted w = T.map (λ { (z , t) →
            let x = ∣ suspMap m w ∣₂ in
            z ℤ[ π'Gr b D ]· x , homPresℤ· pair x z
              ∙ cong (z ℤ[ π'Gr b F.fib ]·_) (Pre.With.commute w j W.square)
              ∙ sym (homPresℤ· (Pre.With.At.by w F.fib) (fst (G.A→B n) W.square) z)
              ∙ cong (fst (Pre.With.At.by w F.fib)) (sym (homPresℤ· (G.A→B n) W.square z) ∙ t)
              ∙ sym (B.natural w s)
              ∙ cong (fst (B.δ b)) (cong ∣_∣₂ (∘∙-idʳ (suspMap (suc b) (suspMap b (suspMap m w))))) }) multiple

          covers : (x : fst (π'Gr (suc (suc b)) Z)) → isInIm pair (fst (B.δ b) x)
          covers x = T.rec T.squash₁ (λ { (v , t) → subst (λ u → isInIm pair (fst (B.δ b) u)) t
            (S.elim {B = λ z → isInIm pair (fst (B.δ b) (fst (iterate m k 3) z))}
              (λ _ → isProp→isSet T.squash₁) lifted v) }) (triple x)

      abstract
        image : (v : fst (π'Gr b F.fib)) → isInKer (F.fib→A b) v → isInIm pair v
        image v q = T.rec T.squash₁ (λ { (y , eq) → subst (isInIm pair) eq (covers y) })
          (B.exact b v q)

        kernel : (x : fst (π'Gr b X)) → isInKer H.E x → isInIm pair (fst H.include x)
        kernel x t = image _ (H.lower x ∙ cong (fst (L.Source.down b)) t
          ∙ pres1 (snd (L.Source.down b)))

        onto-H : ((u : fst (π'Gr b D)) → isInKer P u) → isSurjective (L.H h (suc b))
        onto-H zero y = T.map (λ { (v , e) → fst (L.Source.up (suc b)) v ,
          cong (fst (L.Target.up (suc b))) (cong (fst (F.A→B (suc b)))
            (Iso.ret (fst (L.Source.adj (suc b))) v) ∙ e)
            ∙ Iso.sec (fst (L.Target.adj (suc b))) y })
          (F.Ker-B→fib⊂Im-A→B b (fst (L.Target.down (suc b)) y)
            (gone _ (F.Im-B→fib⊂Ker-fib→A b _ T.∣ fst (L.Target.down (suc b)) y , refl ∣₁)))
          where
          gone : (v : fst (π'Gr b F.fib)) → isInKer (F.fib→A b) v → v ≡ 1π' (suc b)
          gone v q = T.rec (S.squash₂ _ _) (λ { (u , t) →
            sym t ∙ cong (fst H.include) (zero u) ∙ pres1 (snd H.include) }) (image v q)
