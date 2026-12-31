{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicMooreComparison where

-- A marked π₂₂ of order three extends across the Moore space.
-- In the absence of π₂₃ this extension is 24-connected. The
-- retraction on π₂₂ is obtained from the degree of the bottom cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import TripleCriterion using (higher)
import LowMoore
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import CellObstruction using (pointed)
open IsGroupHom using (pres1)

module P = LowMoore.Space 21 3
open P public using (M)
private
  K = π'Gr 21 M
  base = S.∣ P.bottom ∣₂
  i = π'∘∙Hom 21 P.bottom
  D = π'Gr 21 P.S
  unit = S.∣ idfun∙ P.S ∣₂

abstract
  connected : isConnected 23 (typ M)
  connected = isConnectedCofib 21 {f = fst P.degree}
    (isConnectedFunCancel' (fst P.degree) (λ _ → tt) 22
      (isConnected→isConnectedFun 23 (sphereConnected 22))
      (isConnected→isConnectedFun 22 (isConnectedSubtr 22 1 (sphereConnected 22))))

private
  abstract
    below : (x : π' 21 M) → x ≡ 1π' 21
    below = S.elim (λ _ → S.isSetPathImplicit) λ u → pointed u
      (T.map (λ q → pt M , funExt q) (sphere 21 (λ x → fst u x ≡ pt M)
        (λ x → isConnectedPath 22 connected _ _)))

    sur : isSurjective i
    sur = post-surjective 21 P.bottom (inrConnected 23 (λ _ → tt) (fst P.degree)
      (isConnected→isConnectedFun 23 (sphereConnected 22)))

    order : pos 3 ℤ[ K ]· base ≡ 1π' 22
    order = P.Into.obstruction M base T.∣ S.∣ idfun∙ M ∣₂ , cong S.∣_∣₂ (∘∙-idʳ P.bottom) ∣₁

  module B = Generated K base 2 order

module On (G : Pointed₀) (c : isConnected 23 (typ G))
  (e : GroupEquiv (ℤGroup/ 3) (π'Gr 21 G)) (gap : isContr (π' 23 G)) where
  private
    H = π'Gr 21 G
    module C = Chart 2 H e using (generates; generator; period)
    r = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) B.hom
    module Ext = P.Into G using (extend; image)

    abstract
      point : fst r C.generator ≡ base
      point = cong (fst B.hom) (retEq (fst e) (1 , tt)) ∙ GroupStr.·IdR (snd K) base

    module Given (h : M →∙ G) (a : S.∣ h ∘∙ P.bottom ∣₂ ≡ C.generator) where
      f = π'∘∙Hom 21 h
      module L = π'LES h
      abstract
        onto : isSurjective f
        onto y = let n = pos (fst (Cubical.Foundations.Equiv.invEq (fst e) y)) in
          T.∣ n ℤ[ K ]· base , homPresℤ· f base n ∙ cong (n ℤ[ H ]·_) a ∙ C.generates y ∣₁

        retract : (x : fst K) → fst r (fst f x) ≡ x
        retract x = T.rec (S.squash₂ _ _) (λ { (z , p) →
          let n , u = πₙ'Sⁿ-gen-by-idfun 21 z
              q = sym p ∙ cong (fst i) u ∙ homPresℤ· i unit n
                ∙ cong (n ℤ[ K ]·_) (cong S.∣_∣₂ (∘∙-idˡ P.bottom))
          in cong (fst r) (cong (fst f) q ∙ homPresℤ· f base n)
            ∙ homPresℤ· r (fst f base) n ∙ cong (n ℤ[ K ]·_) (cong (fst r) a ∙ point) ∙ sym q }) (sur x)

        low : isContr (π' 21 L.fib)
        low = 1π' 21 , λ x → T.rec (S.squash₂ _ _) (λ { (y , p) →
          sym (L.Im-A→B⊂Ker-B→fib 20 y (onto y)) ∙ p })
          (L.Ker-fib→A⊂Im-B→fib 20 x
            (below _))

        high : isContr (π' 22 L.fib)
        high = 1π' 22 , λ x → T.rec (S.squash₂ _ _) (λ { (y , p) →
          sym (pres1 (snd (L.B→fib 21))) ∙ cong (fst (L.B→fib 21)) (isContr→isProp gap _ _) ∙ p })
          (L.Ker-fib→A⊂Im-B→fib 21 x (sym (retract _) ∙ cong (fst r)
            (L.Im-fib→A⊂Ker-A→B 21 _ T.∣ x , refl ∣₁) ∙ pres1 (snd r)))

        covers : isConnectedFun 24 (fst h)
        covers y = Tr.rec isPropIsContr (λ p → subst (λ z → isConnected 24 (fiber (fst h) z)) p
          (higher L.fib 21 (higher L.fib 20 (isConnectedFunCancel' (fst h) (λ _ → tt) 22
            (isConnected→isConnectedFun 23 c) (isConnected→isConnectedFun 22
              (isConnectedSubtr 22 1 connected)) (pt G)) low) high))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 21 c) (pt G) y))

  abstract
    comparison : T.∥ Σ[ h ∈ (M →∙ G) ] isConnectedFun 24 (fst h) ∥₁
    comparison = T.rec T.squash₁ (λ { (v , p) → choose v p }) (Ext.extend C.generator (C.period _))
      where
      choose : (v : S.∥ M →∙ G ∥₂) → Ext.image v ≡ C.generator →
        T.∥ Σ[ h ∈ (M →∙ G) ] isConnectedFun 24 (fst h) ∥₁
      choose = S.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
        λ h p → T.∣ h , Given.covers h p ∣₁
