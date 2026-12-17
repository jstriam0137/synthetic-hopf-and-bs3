{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreExponent where

-- When πₙ₊₂ of the sphere vanishes, a period of πₙ₊₁ also kills
-- πₙ₊₂ of a cone on any self-map, in the excision range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv; equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr'; isConnectedFun≤)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'Iso; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
import StemSeven.MooreCone as Cone
open import HopfKernel.AttachmentKernel using (post-surjective)

module At (r n d : ℕ) (range : suc n + 1 ≤ suc r + r)
  (small : Exponent d (π'Gr n (S₊∙ (suc r))))
  (zero : isContr (π' (suc (suc n)) (S₊∙ (suc r))))
  (f : S₊ (suc r) → S₊ (suc r)) where
  open Cone.On r f using (X; Y; module Q; rim; connected)
  private
    open IsGroupHom
    j = π'∘∙Hom n rim
    ∂ = Q.B→fib n
    i = Q.A→B (suc n)

    abstract
      fibre : Exponent d (π'Gr n Q.fib)
      fibre x = T.rec (ST.squash₂ _ _) (λ { (v , e) →
        cong (pos d ℤ[ π'Gr n Q.fib ]·_) (sym e) ∙ sym (homPresℤ· j v (pos d))
          ∙ cong (fst j) (small v) ∙ pres1 (snd j) })
        (post-surjective n rim (isConnectedFun≤ _ _ _ range connected) x)

      entry : (v : π' (suc (suc n)) X) → v ≡ 1π' (suc (suc n))
      entry v = Tr.rec (ST.squash₂ _ _) adjust
        (fst (isConnectedPath 1 (isConnectedSubtr' r 2 (sphereConnected (suc r)))
          (pt X) (ptSn (suc r))))
        where
        adjust : pt X ≡ ptSn (suc r) → v ≡ 1π' (suc (suc n))
        adjust p = isoFunInjective (equivToIso (fst
          (π'Iso {A = X} {B = S₊∙ (suc r)} (suc n) (idEquiv _ , p))))
          _ _ (isContr→isProp zero _ _)

  abstract
    bound : Exponent d (π'Gr (suc n) Y)
    bound x = T.rec (ST.squash₂ _ _) (λ { (v , e) →
      sym e ∙ cong (fst i) (entry v) ∙ pres1 (snd i) })
      (Q.Ker-B→fib⊂Im-A→B n _ (homPresℤ· ∂ x (pos d) ∙ fibre (fst ∂ x)))
