{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreIncidence where

-- Two bounds on a Moore space. Above a nonzero incidence the first
-- stem surjects. In the suspension range the bottom contribution is
-- killed by the absolute incidence itself.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Int using (pos; abs; ·lCancel)
open import Cubical.Data.Nat using (ℕ; suc; snotz; _+_; _∸_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isConnectedSuspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import StemSeven.EtaPre using (module With)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import CellObstruction using (pointed; Degree; module Arithmetic)
import StemSeven.MooreCone as Cone
open IsGroupHom

module Action (m r : ℕ) (c : 1 ≤ ((m + suc m) ∸ r)) where
  A = S₊∙ (suc (suc m))
  H = π'Gr (suc r) A
  abstract
    scale : {k : ℕ} (f : A →∙ A) (deg : Degree (suc m) f k) →
      (y : fst H) → fst (π'∘∙Hom (suc r) f) y ≡ fst deg ℤ[ H ]· y
    scale f deg = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
      T.rec (ST.squash₂ _ _) (λ { (β , q) →
        let by = With.At.by β A in
        cong (fst (π'∘∙Hom (suc r) f)) (sym (cong ST.∣_∣₂ q))
          ∙ cong (fst by) (snd (snd deg)) ∙ homPresℤ· by ST.∣ idfun∙ A ∣₂ (fst deg)
          ∙ cong (fst deg ℤ[ H ]·_) (cong ST.∣_∣₂ (∘∙-idʳ (suspMap r β) ∙ q)) })
        (isConnectedSuc→isSurjection {n = 0}
          (isConnectedFun≤ 1 _ _ c (isConnectedSuspMap r m)) v)

module Pair (m : ℕ) (u : S₊ (suc m) → S₊ (suc m)) where
  private f = suspFun u
  open Cone.On (suc m) f
  A = S₊∙ n
  g : A →∙ A
  g = f , refl

  module At (k : ℕ) (range : suc k + 1 ≤ (n + suc m)) where
    G = π'Gr (suc k) Y
    H = π'Gr k A
    r = π'∘∙Hom k g
    δ = Q.B→fib k
    b = Q.A→B (suc k)
    a = π'∘∙Hom k rim
    abstract
      square : (x : fst H) → fst r x ≡ fst (Q.fib→A k) (fst a x)
      square = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
        (cong (_∘∙ u) (ΣPathP (refl , rUnit refl)) ∙ ∘∙-assoc (fst , refl) rim u)

      lift-bottom : (d : ℕ) → ((y : fst H) → fst r y ≡ 1π' (suc k) →
          pos d ℤ[ H ]· y ≡ 1π' (suc k)) →
        (x : fst G) → isInIm b (pos d ℤ[ G ]· x)
      lift-bottom d kill x = Q.Ker-B→fib⊂Im-A→B k _ (homPresℤ· δ x (pos d) ∙
        T.rec (ST.squash₂ _ _) (λ { (v , t) →
          cong (pos d ℤ[ π'Gr k Q.fib ]·_) (sym t) ∙ sym (homPresℤ· a v (pos d))
          ∙ cong (fst a) (kill v (square v ∙ cong (fst (Q.fib→A k)) t
            ∙ Q.Im-B→fib⊂Ker-fib→A k _ T.∣ x , refl ∣₁)) ∙ pres1 (snd a) })
          (post-surjective k rim (isConnectedFun≤ _ _ _ range connected) (fst δ x)))
      bound : (e d : ℕ) → ((v : fst (π'Gr (suc k) X)) →
        pos e ℤ[ G ]· fst b v ≡ 1π' (suc (suc k))) →
        ((y : fst H) → fst r y ≡ 1π' (suc k) → pos d ℤ[ H ]· y ≡ 1π' (suc k)) →
        Exponent (e · d) G
      bound e d low high x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
        multiply G x e d ∙ cong (pos e ℤ[ G ]·_) (sym t) ∙ low v }) (lift-bottom d high x)

      four : (c : 1 ≤ ((m + suc m) ∸ k)) → Degree (suc m) g 4 →
        Exponent 2 H → Exponent 8 G
      four c deg e = bound 4 2 low (λ x _ → e x)
        where
        post : GroupHom (π'Gr (suc k) A) (π'Gr (suc k) A)
        post = π'∘∙Hom (suc k) g
        zero : (x : fst (π'Gr (suc k) A)) → fst b (fst post x) ≡ 1π' (suc (suc k))
        zero = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          pointed (bottom ∘∙ (g ∘∙ v)) T.∣ P.inl tt , funExt (λ z → sym (P.push (fst v z))) ∣₁
        low : (v : fst (π'Gr (suc k) A)) → pos 4 ℤ[ G ]· fst b v ≡ 1π' (suc (suc k))
        low v = cong (λ j → pos j ℤ[ G ]· fst b v) (sym (fst (snd deg)))
          ∙ Arithmetic.positive G (fst b v) (fst deg) (sym (homPresℤ· b v (fst deg))
            ∙ cong (fst b) (sym (Action.scale m k c g deg v)) ∙ zero v)

  module First (range : suc (suc m) + 1 ≤ (n + suc m)) (c : 1 ≤ ((m + suc m) ∸ m)) where
    open At (suc m) range
    integer : GroupHom H ℤGroup
    integer = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ (suc m))

    abstract
      cancel : (k : ℕ) (x : fst H) → pos (suc k) ℤ[ H ]· x ≡ 1π' n → x ≡ 1π' n
      cancel k x e = isoFunInjective (fst (πₙ'Sⁿ≅ℤ (suc m))) x _
        (·lCancel (pos (suc k)) (fst integer x) (fst integer (1π' n))
          (ℤ·≡· (pos (suc k)) (fst integer x) ∙ sym (homPresℤ· integer x (pos (suc k)))
            ∙ cong (fst integer) (e ∙ sym (rUnitℤ· H (pos (suc k))))
            ∙ homPresℤ· integer (1π' n) (pos (suc k))
            ∙ sym (ℤ·≡· (pos (suc k)) (fst integer (1π' n)))) (λ q → snotz (cong abs q)))

      first : (k : ℕ) → Degree (suc m) g (suc k) → Exponent 2 (π'Gr n A) → Exponent 2 G
      first k deg e = bound 2 1 (λ v → sym (homPresℤ· b v (pos 2))
        ∙ cong (fst b) (e v) ∙ pres1 (snd b))
        (λ x p → cong (pos 1 ℤ[ H ]·_) (cancel k x
          (cong (λ j → pos j ℤ[ H ]· x) (sym (fst (snd deg)))
            ∙ Arithmetic.positive H x (fst deg) (sym (Action.scale m m c g deg x) ∙ p)))
            ∙ rUnitℤ· H (pos 1))
