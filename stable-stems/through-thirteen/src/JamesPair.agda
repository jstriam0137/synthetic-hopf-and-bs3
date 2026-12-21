{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesPair where

-- A two-sphere approximation in the first dimension beyond
-- excision for the bottom sphere alone.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; isInIm; isSurjective; isInjective; IsGroupHom)
open import HopfKernel.AttachmentKernel using (post-surjective)

open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Wedge using (_⋁∙ₗ_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import CellObstruction using (pointed; free)
import FibreConeExcision as Ex
import SuspendedClasses
open import TripleCriterion using (higher)

-- In the range of surjectivity of the gap, injectivity on the
-- attaching group forces the next boundary to be zero.
module Quotient (n a b : ℕ) (range : a + b ≡ suc n + 1)
    {A Z : Pointed₀} (cA : isConnected (suc a) (typ A))
    (h : A →∙ Z) (ch : isConnectedFun (suc b) (fst h)) where
  Y : Pointed₀
  Y = P.cofib (fst h) , P.inl tt
  j : Z →∙ Y
  j = P.inr , sym (cong P.inr (snd h)) ∙ sym (P.push (pt A))

  private
    module L = π'LES j
    module BM = BlakersMassey□ (λ _ → tt) (fst h) a b
      (isConnected→isConnectedFun _ cA) ch

    reverse : Iso (Σ (Unit × typ Z) BM.PushoutPath×) (typ L.fib)
    Iso.fun reverse ((tt , z) , p) = z , sym p
    Iso.inv reverse (z , p) = (tt , z) , sym p
    Iso.sec reverse _ = refl
    Iso.ret reverse _ = refl

    gap : A →∙ L.fib
    fst gap = Iso.fun reverse ∘ BM.toPullback
    snd gap = ΣPathP (snd h , compPath-filler' (sym (cong P.inr (snd h))) (sym (P.push (pt A))))

    onto : isSurjective (π'∘∙Hom n gap)
    onto = post-surjective n gap (subst (λ k → isConnectedFun k (fst gap)) range
      (isConnectedComp _ _ _ (isEquiv→isConnected _ (isoToIsEquiv reverse) _)
        BM.isConnected-toPullback))

    agrees : (x : π' (suc n) A) →
      fst (L.fib→A n) (fst (π'∘∙Hom n gap) x) ≡ fst (π'∘∙Hom n h) x
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
      (sym (∘∙-assoc (fst , refl) gap g) ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit (snd h)))))

  abstract
    surjects : isInjective (π'∘∙Hom n h) → isSurjective (π'∘∙Hom (suc n) j)
    surjects mono x = L.Ker-B→fib⊂Im-A→B n x
      (T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
        ∙ cong (fst (π'∘∙Hom n gap)) (mono v (sym (agrees v)
          ∙ cong (fst (L.fib→A n)) t
          ∙ L.Im-B→fib⊂Ker-fib→A n _ T.∣ x , refl ∣₁))
        ∙ IsGroupHom.pres1 (snd (π'∘∙Hom n gap)) })
        (onto (fst (L.B→fib n) x)))

-- The relative version of the first nonzero group criterion.
abstract
  one-higher : {A B : Pointed₀} (n : ℕ) (u : A →∙ B) →
    isConnected 2 (typ B) → isConnectedFun (suc (suc n)) (fst u) →
    isInjective (π'∘∙Hom n u) → isSurjective (π'∘∙Hom (suc n) u) →
    isConnectedFun (suc (suc (suc n))) (fst u)
  one-higher {B = B} n u conn c mono onto y = Tr.rec isPropIsContr
    (λ p → subst (λ z → isConnected (suc (suc (suc n))) (fiber (fst u) z)) p
      (higher L.fib n (c (pt B)) (1π' (suc n) , λ x → sym (zero x))))
    (fst (isConnectedPath 1 conn (pt B) y))
    where
    module L = π'LES u
    zero : (x : π' (suc n) L.fib) → x ≡ 1π' (suc n)
    zero x = T.rec (ST.squash₂ _ _) (λ { (z , p) → sym p ∙ L.Im-A→B⊂Ker-B→fib n z (onto z) })
      (L.Ker-fib→A⊂Im-B→fib n x (mono _ (L.Im-fib→A⊂Ker-A→B n _ T.∣ x , refl ∣₁)))

  -- A subgroup containing the kernel and surjecting to the quotient
  -- is the whole group. No commutativity is needed.
  surjective-extension : {U G H : Group₀} (a : GroupHom U G) (q : GroupHom G H) →
    ((x : fst G) → isInKer q x → isInIm a x) →
    ((y : fst H) → T.∥ fiber (fst q ∘ fst a) y ∥₁) → isSurjective a
  surjective-extension {U} {G} {H} a q kernel onto x =
    T.rec T.squash₁ (λ { (v , t) → T.map (λ { (w , e) →
      w U.· v , pres· (snd a) _ _ ∙ cong (G._· fst a v) e
        ∙ sym (G.·Assoc _ _ _) ∙ cong (x G.·_) (G.·InvL _) ∙ G.·IdR _ })
      (kernel (x G.· G.inv (fst a v)) (pres· (snd q) _ _
        ∙ cong (fst q x H.·_) (presinv (snd q) _ ∙ cong H.inv t) ∙ H.·InvR _)) })
      (onto (fst q x))
    where
    open IsGroupHom
    module U = GroupStr (snd U)
    module G = GroupStr (snd G)
    module H = GroupStr (snd H)

W = S₊∙ 7 ⋁∙ₗ S₊∙ 10

private
  abstract
    connected : isConnected 8 (typ W)
    connected = isConnectedFun→isConnected 8
      (isConnectedFunCancel (P.inr {f = λ _ → ptSn 7} {g = λ _ → ptSn 10}) (λ _ → tt) 7
        (inrConnected 7 (λ _ → ptSn 7) (λ _ → ptSn 10) (isConnectedPoint 7 (sphereConnected 7) _))
        (isConnected→isConnectedFun 8 (isConnectedSubtr 8 3 (sphereConnected 10))))

-- Adjoining a lift of a quotient generator raises connectivity
-- by one. This reaches the excision bound in degree 16.
module At {F : Pointed₀} (r : S₊∙ 7 →∙ F) (c : isConnectedFun 10 (fst r)) where
  Q = P.cofib∙ (fst r)
  j : F →∙ Q
  j = P.inr , sym (cong P.inr (snd r)) ∙ sym (P.push (ptSn 7))

  f : (S₊∙ 10 →∙ F) → W →∙ F
  fst (f v) (P.inl x) = fst r x
  fst (f v) (P.inr y) = fst v y
  fst (f v) (P.push _ i) = (snd r ∙ sym (snd v)) i
  snd (f v) = snd r

  private
    module E = Quotient 8 7 3 refl (sphereConnected 7) r (isConnectedFunSubtr 4 6 _ c)
    abstract
      generator : isInjective (π'∘∙Hom 8 r) →
        (g : S₊∙ 10 →∙ Q) → isSurjective (π'∘∙Hom 9 g) →
        T.∥ Σ[ v ∈ (S₊∙ 10 →∙ F) ] isSurjective (π'∘∙Hom 9 (j ∘∙ v)) ∥₁
      generator mono g onto = T.rec T.squash₁ (λ { (x , e) → choose x e })
        (E.surjects mono ST.∣ g ∣₂)
        where
        choose : (x : π' 10 F) → fst (π'∘∙Hom 9 j) x ≡ ST.∣ g ∣₂ →
          T.∥ Σ[ v ∈ (S₊∙ 10 →∙ F) ] isSurjective (π'∘∙Hom 9 (j ∘∙ v)) ∥₁
        choose = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
          λ v e → T.map (λ p → v , subst (λ u → isSurjective (π'∘∙Hom 9 u)) (sym p) onto)
            (Iso.fun (ST.PathIdTrunc₀Iso {a = j ∘∙ v} {b = g}) e)

    left : S₊∙ 7 →∙ W
    left = P.inl , refl
    right : S₊∙ 10 →∙ W
    right = P.inr , sym (P.push tt)

    conn : isConnected 3 (typ F)
    conn = isConnectedFun→isConnected 3 (isConnectedFunCancel (fst r) (λ _ → tt) 2
      (isConnectedFunSubtr 2 8 _ c) (isConnected→isConnectedFun 3 (isConnectedSubtr 3 5 (sphereConnected 7))))

    cl : isConnectedFun 10 (fst left)
    cl = inlConnected 10 (λ _ → ptSn 7) (λ _ → ptSn 10) (isConnectedPoint 10 (sphereConnected 10) _)

    module Base = Ex.Attachment 9 7 4 refl (sphereConnected 7) r (isConnectedFunSubtr 5 5 _ c)

    -- Test injectivity in degree 9 on the left sphere. In degree
    -- 10 the right sphere covers the quotient, the left the kernel.
    module Pair (v : S₊∙ 10 →∙ F) where
      a = π'∘∙Hom 9 (f v)
      q = π'∘∙Hom 9 j

      abstract
        on-left : (n : ℕ) (x : π' (suc n) (S₊∙ 7)) →
          fst (π'∘∙Hom n (f v)) (fst (π'∘∙Hom n left) x) ≡ fst (π'∘∙Hom n r) x
        on-left n = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          SuspendedClasses.pointed conn (f v ∘∙ (left ∘∙ u)) (r ∘∙ u) refl

        on-right : (x : π' 10 (S₊∙ 10)) →
          fst q (fst a (fst (π'∘∙Hom 9 right) x)) ≡ fst (π'∘∙Hom 9 (j ∘∙ v)) x
        on-right = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong (fst q) (SuspendedClasses.pointed conn (f v ∘∙ (right ∘∙ u)) (v ∘∙ u) refl)
            ∙ cong ST.∣_∣₂ (sym (∘∙-assoc j v u))

        mono : isInjective (π'∘∙Hom 8 r) → isInjective (π'∘∙Hom 8 (f v))
        mono inject x p = T.rec (ST.squash₂ _ _) (λ { (w , e) → sym e
          ∙ cong (fst (π'∘∙Hom 8 left)) (inject w
            (sym (on-left 8 w) ∙ cong (fst (π'∘∙Hom 8 (f v))) e ∙ p))
          ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 8 left)) })
          (post-surjective 8 left cl x)

        onto : isSurjective (π'∘∙Hom 9 (j ∘∙ v)) → isSurjective a
        onto sur = surjective-extension a q
          (λ x p → T.map (λ { (u , e) → fst (π'∘∙Hom 9 left) u , on-left 9 u ∙ e })
            (Base.kernel x p))
          (λ y → T.map (λ { (u , e) → fst (π'∘∙Hom 9 right) u , on-right u ∙ e }) (sur y))

        high : isInjective (π'∘∙Hom 8 r) → isSurjective (π'∘∙Hom 9 (j ∘∙ v)) →
          isConnectedFun 11 (fst (f v))
        high inject sur = one-higher 8 (f v) (isConnectedSubtr 2 1 conn)
          (isConnectedFunCancel (fst left) (fst (f v)) 9 (isConnectedFunSubtr 9 1 _ cl) c)
          (mono inject) (onto sur)

    -- The collapse for the pair factors through Q. Thus an
    -- exponent on Q suffices, without computing the new cofiber.
    module ThroughPair (v : S₊∙ 10 →∙ F) (high : isConnectedFun 11 (fst (f v))) where
      module B = Ex.Attachment 15 7 10 refl connected (f v) high

      extend : typ Q → typ B.Y
      extend (P.inl _) = P.inl tt
      extend (P.inr x) = P.inr x
      extend (P.push z i) = P.push (P.inl z) i

      abstract
        image : (x : π' 16 F) → isInKer (π'∘∙Hom 15 j) x → isInIm (π'∘∙Hom 15 (f v)) x
        image x t = B.kernel x (descend x t)
          where
          descend : (y : π' 16 F) → isInKer (π'∘∙Hom 15 j) y → isInKer (π'∘∙Hom 15 B.j) y
          descend = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
            λ u e → pointed (B.j ∘∙ u) (T.map (λ { (z , p) →
              extend z , cong (extend ∘_) p }) (free (j ∘∙ u) e))

  abstract
    cover : (m : ℕ) → isInjective (π'∘∙Hom 8 r) →
      (g : S₊∙ 10 →∙ Q) → isSurjective (π'∘∙Hom 9 g) → Exponent m (π'Gr 15 Q) →
      T.∥ Σ[ h ∈ (W →∙ F) ] ((x : π' 16 F) → isInIm (π'∘∙Hom 15 h) (pos m ℤ[ π'Gr 15 F ]· x)) ∥₁
    cover m mono g onto exp = T.map (λ { (v , t) → f v ,
      λ x → ThroughPair.image v (Pair.high v mono t) _ (homPresℤ· (π'∘∙Hom 15 j) x (pos m) ∙ exp _) })
      (generator mono g onto)
