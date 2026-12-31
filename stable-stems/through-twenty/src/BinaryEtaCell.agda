{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryEtaCell where

-- The two-cell complex M(ℤ/2,9) models the fibre of S⁸→K(ℤ,8)
-- through dimension ten. On the first two homotopy groups the
-- comparison sends the bottom class and its η-product to η and η².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber; retEq)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import IntegralEightCell as I using (F; X; o; s; conn)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.ClassicalLow using (module H)
open import SuspendedEtaChain using (η₃)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupEquiv; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import TripleCriterion using (higher)
import LowMoore
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import CellObstruction using (pointed)
open IsGroupHom using (pres1)

module P = LowMoore.Space 8 2
open P public using (M)
private
  K = π'Gr 8 M
  base = S.∣ P.bottom ∣₂
  i = π'∘∙Hom 8 P.bottom
  D = π'Gr 8 P.S
  unit = S.∣ idfun∙ P.S ∣₂

abstract
  connected : isConnected 10 (typ M)
  connected = isConnectedCofib 8 {f = fst P.degree}
    (isConnectedFunCancel' (fst P.degree) (λ _ → tt) 9
      (isConnected→isConnectedFun 10 (sphereConnected 9))
      (isConnected→isConnectedFun 9 (isConnectedSubtr 9 1 (sphereConnected 9))))

private
  abstract
    below : (x : π' 8 M) → x ≡ 1π' 8
    below = S.elim (λ _ → S.isSetPathImplicit) λ u → pointed u
      (T.map (λ q → pt M , funExt q) (sphere 8 (λ x → fst u x ≡ pt M)
        (λ x → isConnectedPath 9 connected _ _)))

    sur : isSurjective i
    sur = post-surjective 8 P.bottom (inrConnected 10 (λ _ → tt) (fst P.degree)
      (isConnected→isConnectedFun 10 (sphereConnected 9)))

    order : pos 2 ℤ[ K ]· base ≡ 1π' 9
    order = P.Into.obstruction M base T.∣ S.∣ idfun∙ M ∣₂ , cong S.∣_∣₂ (∘∙-idʳ P.bottom) ∣₁

  module B = Generated K base 1 order

private
  module A = I.L
  t = A.fib→A 8
  u = A.fib→A 9
  G = F
  H = π'Gr 8 (S₊∙ 8)
  H′ = π'Gr 9 (S₊∙ 8)
  c = conn o
  module Ext = P.Into G using (extend; image)
  abstract
    inject : isInjective t
    inject x p = T.rec (S.squash₂ _ _) (λ { (y , q) → sym q ∙ cong (fst (A.B→fib 8)) (ten y)
      ∙ pres1 (snd (A.B→fib 8)) }) (A.Ker-fib→A⊂Im-B→fib 8 x p)
      where
      ten : (y : π' 10 I.K) → y ≡ 1π' 10
      ten = S.elim (λ _ → S.isSetPathImplicit) λ f → cong S.∣_∣₂
        (isConnected→∙ {A = S₊∙ 10} {B = I.K} 10 0
          (isConnectedSubtr 10 1 (sphereConnected 10)) (Tr.isOfHLevelTrunc 10) f _)
    onto₉ : isSurjective t
    onto₉ x = A.Ker-A→B⊂Im-fib→A 8 x (nine _)
      where
      nine : (y : π' 9 I.K) → y ≡ 1π' 9
      nine = S.elim (λ _ → S.isSetPathImplicit) λ f → cong S.∣_∣₂
        (isConnected→∙ {A = S₊∙ 9} {B = I.K} 10 0 (sphereConnected 9) (Tr.isOfHLevelTrunc 10) f _)

    eleven : (x : π' 11 I.K) → x ≡ 1π' 11
    eleven = S.elim (λ _ → S.isSetPathImplicit) λ f → cong S.∣_∣₂
      (isConnected→∙ {A = S₊∙ 11} {B = I.K} 10 0
        (isConnectedSubtr 10 2 (sphereConnected 11)) (Tr.isOfHLevelTrunc 10) f _)

    mono : isInjective u
    mono x p = T.rec (S.squash₂ _ _) (λ { (y , q) → sym q ∙ cong (fst (A.B→fib 9)) (eleven y)
      ∙ pres1 (snd (A.B→fib 9)) }) (A.Ker-fib→A⊂Im-B→fib 9 x p)

module Build (e : I.Coordinate) (α : S₊∙ 9 →∙ S₊∙ 8) (β : S₊∙ 10 →∙ S₊∙ 9)
  (mark : fst (fst e) (1 , tt) ≡ S.∣ α ∣₂)
  (b : Σ[ a ∈ GroupEquiv (ℤGroup/ 2) H′ ] fst (fst a) (1 , tt) ≡ S.∣ α ∘∙ β ∣₂) where
  module C = Chart 1 H e using (generates; generator)
  r = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) B.hom
  module C′ = Chart 1 H′ (fst b) using (generates; generator)
  private

    abstract
      point : fst r C.generator ≡ base
      point = cong (fst B.hom) (retEq (fst e) (1 , tt)) ∙ GroupStr.·IdR (snd K) base

    module Given (h : M →∙ G) (a : fst t S.∣ h ∘∙ P.bottom ∣₂ ≡ C.generator) where
      f = compGroupHom (π'∘∙Hom 8 h) t
      f′ = compGroupHom (π'∘∙Hom 9 h) u
      module L = π'LES h
      abstract
        onto : isSurjective f
        onto y = let n = pos (fst (Cubical.Foundations.Equiv.invEq (fst e) y)) in
          T.∣ n ℤ[ K ]· base , homPresℤ· f base n ∙ cong (n ℤ[ H ]·_) a ∙ C.generates y ∣₁

        sur₉ : isSurjective (π'∘∙Hom 8 h)
        sur₉ y = T.map (λ { (x , q) → x , isInjective→isMono t inject q }) (onto (fst t y))

        mark′ : fst f′ S.∣ P.bottom ∘∙ β ∣₂ ≡ C′.generator
        mark′ = cong S.∣_∣₂ (sym (∘∙-assoc (fst , refl) h (P.bottom ∘∙ β))
          ∙ sym (∘∙-assoc ((fst , refl) ∘∙ h) P.bottom (β))
          ∙ cong (_∘∙ β) (∘∙-assoc (fst , refl) h P.bottom))
          ∙ cong (S.map (_∘∙ β)) (a ∙ mark) ∙ sym (snd b)

        sur₁₀ : isSurjective (π'∘∙Hom 9 h)
        sur₁₀ y = let n = pos (fst (Cubical.Foundations.Equiv.invEq (fst (fst b)) (fst u y)))
                      z = S.∣ P.bottom ∘∙ β ∣₂
          in T.∣ n ℤ[ π'Gr 9 M ]· z , isInjective→isMono u mono
            (homPresℤ· f′ z n ∙ cong (n ℤ[ H′ ]·_) mark′ ∙ C′.generates (fst u y)) ∣₁

        retract : (x : fst K) → fst r (fst f x) ≡ x
        retract x = T.rec (S.squash₂ _ _) (λ { (z , p) →
          let n , u = πₙ'Sⁿ-gen-by-idfun 8 z
              q = sym p ∙ cong (fst i) u ∙ homPresℤ· i unit n
                ∙ cong (n ℤ[ K ]·_) (cong S.∣_∣₂ (∘∙-idˡ P.bottom))
          in cong (fst r) (cong (fst f) q ∙ homPresℤ· f base n)
            ∙ homPresℤ· r (fst f base) n ∙ cong (n ℤ[ K ]·_) (cong (fst r) a ∙ point) ∙ sym q }) (sur x)

        low : isContr (π' 8 L.fib)
        low = 1π' 8 , λ x → T.rec (S.squash₂ _ _) (λ { (y , p) →
          sym (L.Im-A→B⊂Ker-B→fib 7 y (sur₉ y)) ∙ p })
          (L.Ker-fib→A⊂Im-B→fib 7 x
            (below _))

        high : isContr (π' 9 L.fib)
        high = 1π' 9 , λ x → T.rec (S.squash₂ _ _) (λ { (y , p) →
          sym (L.Im-A→B⊂Ker-B→fib 8 y (sur₁₀ y)) ∙ p })
          (L.Ker-fib→A⊂Im-B→fib 8 x (sym (retract _) ∙ cong (fst r) (cong (fst t)
            (L.Im-fib→A⊂Ker-A→B 8 _ T.∣ x , refl ∣₁) ∙ pres1 (snd t)) ∙ pres1 (snd r)))

        covers : isConnectedFun 11 (fst h)
        covers y = Tr.rec isPropIsContr (λ p → subst (λ z → isConnected 11 (fiber (fst h) z)) p
          (higher L.fib 8 (higher L.fib 7 (isConnectedFunCancel' (fst h) (λ _ → tt) 9
            (isConnected→isConnectedFun 10 c) (isConnected→isConnectedFun 9
              (isConnectedSubtr 9 1 connected)) (pt G)) low) high))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 8 c) (pt G) y))

  abstract
    comparison : T.∥ Σ[ h ∈ (M →∙ G) ] isConnectedFun 11 (fst h) ∥₁
    comparison = T.rec T.squash₁ (λ { (y , q) → T.rec T.squash₁
      (λ { (v , p) → choose v (cong (fst t) p ∙ q) }) (Ext.extend y (I.On.order e y)) })
      (onto₉ C.generator)
      where
      choose : (v : S.∥ M →∙ G ∥₂) → fst t (Ext.image v) ≡ C.generator →
        T.∥ Σ[ h ∈ (M →∙ G) ] isConnectedFun 11 (fst h) ∥₁
      choose = S.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
        λ h p → T.∣ h , Given.covers h p ∣₁
