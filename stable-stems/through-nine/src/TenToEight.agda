{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenToEight where

-- The two top cells form a Moore quotient of order five. Its tenth
-- homotopy group vanishes, so a ten-sphere misses both cells up to homotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; secEq; invEq; fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int using (ℤ; pos; abs; ·rCancel)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StableStems.ClassicalLow using (first; module H)
open import StemSeven.MooreTop using (D; unit; Degree; top)
open import StemSeven.CircleExponents using (Exponent)
import StemSeven.ConeDivisor as Div
import StemSeven.Cyclic120 as Cyclic
import StemSeven.MooreCone as Cone
import StemSeven.EtaPre as Pre

private
  open IsGroupHom

  abstract
    cancel : (G : Group₀) (x : fst G) → pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
      pos 5 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → x ≡ GroupStr.1g (snd G)
    cancel G x p q = sym (U.·IdR x) ∙ sym (cong (x U.·_)
      (cong (λ y → x U.· (x U.· y)) p ∙ p)) ∙ q
      where module U = GroupStr (snd G)

    -- Every class of π₁₀(S⁹) is suspended, so precomposition with it
    -- is additive. Its image is killed both by two and by five.
    killed : {Y : Pointed₀} (i : S₊∙ 9 →∙ Y) (m n : ℕ) →
      Exponent m (H.G 6) → Exponent n (π'Gr 8 Y) →
      (coprime : (G : Group₀) (x : fst G) → pos m ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
        pos n ℤ[ G ]· x ≡ GroupStr.1g (snd G) → x ≡ GroupStr.1g (snd G)) →
      (x : π' 10 (S₊∙ 9)) → fst (π'∘∙Hom 9 i) x ≡ 1π' 10
    killed {Y} i m n two five coprime x = coprime G (fst post x)
      (sym (homPresℤ· post x (pos m)) ∙ cong (fst post) (two x) ∙ pres1 (snd post))
      (cong (λ y → pos n ℤ[ G ]· fst post y) (sym (secEq e x)) ∙ all (invEq e x))
      where
      G : Group₀
      G = π'Gr 9 Y
      post : GroupHom (H.G 6) (π'Gr 9 Y)
      post = π'∘∙Hom 9 i
      e : fst (H.G 5) ≃ fst (H.G 6)
      e = fst (H.step 5)
      all : (y : fst (H.G 5)) → pos n ℤ[ π'Gr 9 Y ]· fst post (fst e y) ≡ 1π' 10
      all = ST.elim (λ _ → ST.isSetPathImplicit) λ a →
        let pre = Pre.With.At.by {m = 8} {n = 7} a Y in
        sym (homPresℤ· pre ∣ i ∣₂ (pos n)) ∙ cong (fst pre) (five ∣ i ∣₂) ∙ pres1 (snd pre)

    nonzero : (h : GroupHom D D) (f : S₊∙ 9 →∙ S₊∙ 9) →
      fst h unit ≡ ∣ f ∣₂ → Degree f 5 → isInjective h
    nonzero h f eq (d , p , q) x null = snd r ∙ cong (_ℤ[ D ]· unit)
      (·rCancel d k (pos 0) (Div.Sphere.product 8 (pos 0) k d (fst h unit)
        (sym null ∙ cong (fst h) (snd r) ∙ homPresℤ· h unit k) (eq ∙ q))
        (λ z → snotz (sym p ∙ cong abs z)))
      where
      r : Σ[ z ∈ ℤ ] x ≡ z ℤ[ D ]· unit
      r = πₙ'Sⁿ-gen-by-idfun 8 x
      k : ℤ
      k = fst r

  module Moore (f : S₊∙ 9 →∙ S₊∙ 9) (deg : Degree f 5) where
    open Cone.On 8 (fst f)
    post = π'∘∙Hom 8 rim
    inc = Q.fib→A 8
    back : X →∙ S₊∙ 9
    back = (λ x → x) , snd f
    adjust = π'∘∙Hom 8 back
    column = compGroupHom post (compGroupHom inc adjust)
    base : S₊∙ 9 ≃∙ X
    base = idEquiv _ , sym (snd f)
    i = bottom ∘∙ ≃∙map base

    abstract
      generator : fst column unit ≡ ∣ f ∣₂
      generator = cong (λ g → fst adjust (fst inc ∣ g ∣₂)) (∘∙-idˡ rim)
        ∙ cong (fst adjust) (cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl))))
        ∙ cong ∣_∣₂ (ΣPathP (refl , sym (lUnit (snd f))))

      mono : isInjective inc
      mono x p = T.rec (ST.squash₂ _ _) (λ { (y , q) → sym q ∙ cong (fst post)
        (nonzero column f generator deg y (cong (fst adjust) (cong (fst inc) q ∙ p)
          ∙ pres1 (snd adjust))) ∙ pres1 (snd post) })
        (post-surjective 8 rim (isConnectedFun≤ _ _ _ (7 , refl) connected) x)

      onto : isSurjective (Q.A→B 9)
      onto x = Q.Ker-B→fib⊂Im-A→B 8 x
        (mono _ (Q.Im-B→fib⊂Ker-fib→A 8 _ T.∣ x , refl ∣₁))

      bottom-null : (x : π' 10 X) → fst (Q.A→B 9) x ≡ 1π' 10
      bottom-null x = cong (fst (Q.A→B 9)) (sym (secEq e x)) ∙ vanishes (invEq e x)
        where
        e : π' 10 (S₊∙ 9) ≃ π' 10 X
        e = fst (π'Iso 9 base)
        vanishes : (y : π' 10 (S₊∙ 9)) → fst (Q.A→B 9) (fst e y) ≡ 1π' 10
        vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ a →
          cong ∣_∣₂ (sym (∘∙-assoc bottom (≃∙map base) a))
            ∙ killed i 2 5 (Cyclic.Chart.period 1 (H.G 6) (first 6)) (top f 5 deg) cancel ∣ a ∣₂

      trivial : (x : π' 10 Y) → x ≡ 1π' 10
      trivial x = T.rec (ST.squash₂ _ _) (λ { (z , p) → sym p ∙ bottom-null z }) (onto x)

open import StemSeven.MooreJamesCell using (R)
open import StemSeven.CellChain using (Chain)
open import StemSeven.PairCollapse using (inc; pair; collapse)
import StemSeven.JamesNine as Nine
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

private
  Zero : Pointed₀ → Type₀
  Zero A = (x : π' 10 A) → x ≡ 1π' 10

  based : Type₀ → Type₀
  based A = Σ[ a ∈ A ] Zero (A , a)

  abstract
    transfer : {A B : Type₀} → A ≃ B → isConnected 2 A → based B →
      (a : A) → Zero (A , a)
    transfer e c p a x = let q = subst based (sym (ua e)) p in
      Tr.rec (ST.squash₂ _ _) (λ r → subst (λ b → Zero (_ , b)) r (snd q) x)
        (fst (isConnectedPath 1 c (fst q) a))

    extend : {A B : Type₀} (u : A → B) → isConnected 3 A → isConnected 4 B →
      isConnected 4 (P.cofib u)
    extend u ca cb = isConnectedCofib 2 (isConnectedFunCancel' u (λ _ → tt) 3
      (isConnected→isConnectedFun 4 cb) (isConnected→isConnectedFun 3 ca))

  module Excision {A B : Type₀} (j : A → B) (ca : isConnected 4 A)
    (cj : isConnectedFun 9 j) where
    module BM = BlakersMassey□ (λ (_ : A) → tt) j 3 8
      (isConnected→isConnectedFun _ ca) cj

    Reaches : (S₊ 10 → B) → Type₀
    Reaches y = T.∥ Σ[ z ∈ (S₊ 10 → A) ] j ∘ z ≡ y ∥₁

    abstract
      factor : (y : S₊ 10 → B) →
        ((x : S₊ 10) → Path (P.cofib j) (P.inl tt) (P.inr (y x))) → Reaches y
      factor y p = T.map (λ h → (λ x → fst (h x)) ,
        funExt λ x → cong (snd ∘ fst) (snd (h x)))
        (Dim.sphere 10 (λ x → fiber BM.toPullback ((tt , y x) , p x))
          (λ x → BM.isConnected-toPullback ((tt , y x) , p x)))

      compress : Zero (P.cofib∙ j) → (y : S₊ 10 → B) → Reaches y
      compress null y = Tr.rec T.squash₁ (λ p → T.rec T.squash₁
        (λ q → factor y (λ x → sym (cong (λ r → fst r x) q)))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = (P.inr ∘ y , p)} {b = const∙ _ _})
          (null ∣ (P.inr ∘ y , p) ∣₂)))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 8 (isConnectedCofib 8 cj))
          (P.inr (y (ptSn 10))) (P.inl tt)))

module On (t : Chain R) where
  open Chain t
  X₈ = P.cofib a₇
  X₁₀ = P.cofib a₉
  j : X₈ → X₁₀
  j = inc a₉ ∘ inc a₈
  w : S₊ 9 → S₊ 9
  w = collapse ∘ a₉

  private
    abstract
      conn : isConnected 4 X₈
      conn = extend a₇ (isConnectedSubtr 3 5 (sphereConnected 7))
        (extend a₆ (isConnectedSubtr 3 4 (sphereConnected 6))
        (extend a₅ (isConnectedSubtr 3 3 (sphereConnected 5))
        (extend a₄ (isConnectedSubtr 3 2 (sphereConnected 4))
        (extend a₃ (isConnectedSubtr 3 1 (sphereConnected 3)) (sphereConnected 3)))))

      step : isConnectedFun 9 j
      step = isConnectedComp (inc a₉) (inc a₈) 9
        (inrConnected 9 (λ _ → tt) a₉
          (isConnected→isConnectedFun 9 (isConnectedSubtr 9 1 (sphereConnected 9))))
        (inrConnected 9 (λ _ → tt) a₈ (isConnected→isConnectedFun 9 (sphereConnected 8)))

      high : Zero (P.cofib∙ j)
      high = T.rec (isPropΠ (λ _ → ST.squash₂ _ _))
        (λ { (p , d) → transfer (pair a₈ a₉) (isConnectedSubtr 2 8 (isConnectedCofib 8 step))
          (P.inl tt , Moore.trivial (w , p) d) (P.inl tt) })
        (Nine.Final.degree-five t)

  abstract
    compress : (y : S₊ 10 → X₁₀) → T.∥ Σ[ z ∈ (S₊ 10 → X₈) ] j ∘ z ≡ y ∥₁
    compress = Excision.compress j conn step high
