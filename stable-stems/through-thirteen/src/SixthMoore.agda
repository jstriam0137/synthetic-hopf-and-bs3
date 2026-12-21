{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthMoore where

-- A first cyclic group in dimension 16 and a gap in dimension 17.
-- Attaching the corresponding Moore space removes both groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective; isSurjective; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import CellObstruction using (pointed)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import TripleCriterion using (higher)
import SuspendedClasses
import ConeEdge
open IsGroupHom
open ST using (∣_∣₂)

module At (m : ℕ) where
  k = suc m
  d = degree 15 (suc k)
  private
    c : isConnectedFun 16 (fst d)
    c = isConnectedFunCancel' (fst d) (λ _ → tt) 16
      (isConnected→isConnectedFun _ (sphereConnected 16))
      (isConnected→isConnectedFun _ (isConnectedSubtr 16 1 (sphereConnected 16)))
    module M = ConeEdge.At 16 15 d (sphereConnected 16) c
  X = M.Y
  low = π'Gr 15 X
  high = π'Gr 17 X
  x = ∣ M.j ∣₂
  module L = GroupStr (snd low)
  module Edge = M.In 16 (13 , refl)

  abstract
    connected : isConnected 17 (typ X)
    connected = isConnectedCofib 15 {f = fst d} c

    killed : pos (suc k) ℤ[ low ]· x ≡ 1π' 16
    killed = sym (source-degree 15 (suc k) M.j) ∙ pointed (M.j ∘∙ d)
      T.∣ P.inl tt , funExt (λ z → sym (P.push z)) ∣₁

    bound : (v : fst high) → pos 4 ℤ[ high ]· v ≡ 1π' 18
    bound v = T.rec (ST.squash₂ _ _) (λ { (w , t) →
      multiply high v 2 2 ∙ cong (pos 2 ℤ[ high ]·_) (sym t)
      ∙ sym (homPresℤ· (M.L.A→B 17) w (pos 2))
      ∙ cong (fst (M.L.A→B 17)) (Chart.period 1 _ (second-stem 12) w)
      ∙ pres1 (snd (M.L.A→B 17)) })
      (Edge.multiples 2 (λ z _ → Chart.period 1 _ (first 13) z) v)

  module Span = Generated low x k killed

  abstract
    covers : isSurjective Span.hom
    covers v = T.map (λ { (w , t) →
      let (z , p) = πₙ'Sⁿ-gen-by-idfun 15 w
          i = (1 , tt)
      in z ℤ[ ℤGroup/ suc k ]· i , homPresℤ· Span.hom i z
        ∙ cong (z ℤ[ low ]·_) (L.·IdR _ ∙ cong ∣_∣₂ (sym (∘∙-idˡ M.j)))
        ∙ sym (homPresℤ· (M.L.A→B 15) ∣ idfun∙ (S₊∙ 16) ∣₂ z)
        ∙ cong (fst (M.L.A→B 15)) (sym p) ∙ t })
      (post-surjective 15 M.j (inrConnected 17 (λ _ → tt) (fst d)
        (isConnected→isConnectedFun 17 (sphereConnected 16))) v)

  module Over (G : Pointed₀) (cg : isConnected 17 (typ G))
    (e : GroupEquiv (ℤGroup/ suc k) (π'Gr 15 G)) (gap : isContr (π' 17 G))
    (w : S₊∙ 16 →∙ G) (mark : ∣ w ∣₂ ≡ fst (fst e) (1 , tt))
    (q : w ∘∙ d ≡ const∙ _ G) where

    include : X →∙ G
    fst include (P.inl _) = pt G
    fst include (P.inr z) = fst w z
    fst include (P.push z i) = fst (q (~ i)) z
    snd include = refl
    b = π'∘∙Hom 15 include

    private
      c₁ : isConnectedFun 16 (fst include)
      c₁ = isConnectedFunCancel' (fst include) (λ _ → tt) 16
        (isConnected→isConnectedFun _ cg)
        (isConnected→isConnectedFun _ (isConnectedSubtr 16 1 connected))
    module C = ConeEdge.At 16 15 include connected c₁
    module A = C.In 15 (14 , refl)
    module B = C.In 17 (12 , refl)

    private
      E = GroupEquiv→GroupHom e
      module L₀ = Chart k (π'Gr 15 G) e
      module N = GroupStr (snd (π'Gr 15 G))
      module K = GroupStr (snd (π'Gr 15 C.Y))

      abstract
        reads : fst b x ≡ fst E (1 , tt)
        reads = SuspendedClasses.pointed (isConnectedSubtr 3 14 cg)
          (include ∘∙ M.j) w refl ∙ mark

        all : (i : fst (ℤGroup/ suc k)) → fst b (Span.map i) ≡ fst E i
        all i = homPresℤ· b x (pos (fst i)) ∙ cong (pos (fst i) ℤ[ π'Gr 15 G ]·_) reads
          ∙ sym (homPresℤ· E (1 , tt) (pos (fst i)))
          ∙ cong (fst E) (Chart.generates k _ Cubical.Algebra.Group.MorphismProperties.idGroupEquiv i)

        inj : isInjective b
        inj v p = T.rec (ST.squash₂ _ _) (λ { (i , t) → sym t
          ∙ cong Span.map (sym (retEq (fst e) i) ∙ cong (invEq (fst e))
            (sym (all i) ∙ cong (fst b) t ∙ p ∙ sym (pres1 (snd E))) ∙ retEq (fst e) (0 , tt))
          ∙ pres1 (snd Span.hom) }) (covers v)

        null : (v : fst low) → isInKer (C.L.A→B 15) (fst b v)
        null = ST.elim (λ _ → ST.isSetPathImplicit)
          (λ f → pointed (C.j ∘∙ (include ∘∙ f))
            T.∣ P.inl tt , funExt (λ z → sym (P.push (fst f z))) ∣₁)

        bottom : (v : π' 16 G) → isInKer (C.L.A→B 15) v
        bottom v = let i = invEq (fst e) v in cong (fst (C.L.A→B 15))
          (sym (all i ∙ secEq (fst e) v)) ∙ null (Span.map i)

        sixteen : isConnected 18 (typ C.Y)
        sixteen = higher C.Y 15 (isConnectedCofib 15 {f = fst include} c₁)
          (1π' 16 , λ y → T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (bottom v) ∙ t })
            (post-surjective 15 C.j (inrConnected 17 (λ _ → tt) (fst include)
              (isConnected→isConnectedFun _ connected)) y))

    abstract
      seventeen : isConnected 19 (typ C.Y)
      seventeen = higher C.Y 16 sixteen (1π' 17 , λ y →
        T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (pres1 (snd (C.L.A→B 16)))
        ∙ cong (fst (C.L.A→B 16)) (isContr→isProp gap _ v) ∙ t }) (A.lifts inj y))
