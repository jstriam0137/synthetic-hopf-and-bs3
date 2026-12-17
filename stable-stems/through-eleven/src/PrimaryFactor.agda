{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryFactor where

-- Choose one orientation of the quaternionic lower coordinate in π₆S³.
-- After precomposition by a suspended right factor, the sign
-- disappears because the suspended factor has order at most two.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; idfun∙; ∘∙-idˡ)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ) renaming (_·_ to _*_)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; abs·)
import Cubical.Data.Nat as Nat
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; ℤ·≡·; rUnitℤ·)
open import HopfKernel.Brunerie using (module Quaternionic)
open import HopfKernel.WhiteheadSquare using (module Four)
open import StemSeven.FourthStem using (q; chart)
open import HopfLiftDesuspension using (suspend-composite-at)
import UnstableQuaternion as Split
import StemSeven.JamesSuspension as S
import StemSeven.EtaPre as Pre

open import PrimaryProjection using (Source; Input; lower; section; term)
open import EtaKernelTests using (A)
open import EtaTop using (B; post; E₃)
open import UnstableClient using (quaternionic)
import SevenAlgebra

private
  open IsGroupHom
  module W = Quaternionic
  module P = Split.Given q chart 5
  module V = GroupStr (snd W.GΣ)
  module L = GroupStr (snd (π'Gr 5 (S₊∙ 3)))
  H = GroupHom-HopfInvariant-π' 2
  Q = ∣ q ∣₂
  E² = compGroupHom S.first W.E

  -- Compute only the absolute value of the top coefficient of w₄.
  abstract
    coordinates : Σ[ n ∈ ℤ ] Σ[ d ∈ π' 6 (S₊∙ 3) ]
      GroupStr._·_ (snd W.G) (n ℤ[ W.G ]· Q) (fst S.first d) ≡ W.square
    coordinates = let
        a = invEq (fst P.splitting) W.square
        deg = πₙ'Sⁿ-gen-by-idfun 6 (fst a)
        n = fst deg
      in n , snd a , cong (λ z → GroupStr._·_ (snd W.G) z (fst S.first (snd a)))
        (cong (n ℤ[ W.G ]·_) (sym (cong ∣_∣₂ (∘∙-idˡ q)))
        ∙ sym (homPresℤ· P.post ∣ idfun∙ (S₊∙ 7) ∣₂ n) ∙ cong (fst P.post) (sym (snd deg)))
        ∙ sym (P.formula (fst a) (snd a)) ∙ secEq (fst P.splitting) W.square

  module Compute (k : ℤ) (d₀ : π' 6 (S₊∙ 3))
    (expression : GroupStr._·_ (snd W.G) (k ℤ[ W.G ]· Q) (fst S.first d₀) ≡ W.square) where
    weight : abs k ≡ 2
    weight = sym (Nat.·-identityʳ (abs k)) ∙ cong (abs k *_) (sym (S.unit q chart))
      ∙ sym (abs· k (fst H Q)) ∙ cong abs (ℤ·≡· k (fst H Q) ∙ sym (homPresℤ· H Q k)
        ∙ sym (cong₂ (GroupStr._·_ (snd ℤGroup))
          refl (S.first-invariant d₀) ∙ GroupStr.·IdR (snd ℤGroup) _)
        ∙ sym (pres· (snd H) (k ℤ[ W.G ]· Q) (fst S.first d₀)) ∙ cong (fst H) expression) ∙ Four.whitehead-invariant

    equation : k ℤ[ W.GΣ ]· fst W.E Q ≡ V.inv (fst E² d₀)
    equation = GroupTheory.invUniqueL W.GΣ
      (cong (V._· fst E² d₀) (sym (homPresℤ· W.E Q k))
        ∙ sym (pres· (snd W.E) (k ℤ[ W.G ]· Q) (fst S.first d₀))
        ∙ cong (fst W.E) expression ∙ W.square-suspends-to-zero)

  module R = Compute (fst coordinates) (fst (snd coordinates)) (snd (snd coordinates))

  module Z = GroupStr (snd Source)
  module X = GroupStr (snd A)
  abstract
    on-post : (b : fst B) → isInKer lower (fst post b)
    on-post b = cong (fst lower) (sym (cong (X._·_ (fst post b)) (pres1 (snd E₃)) ∙ X.·IdR _))
      ∙ cong snd (retEq (fst (quaternionic 13)) (b , 1π' 14))

  module At (v : Input) where
    pre = Pre.With.At.by v (S₊∙ 4)
    read = compGroupHom pre lower

    abstract
      on-hopf : isInKer read Q
      on-hopf = on-post ∣ suspMap 13 v ∣₂

      on-first : (u : π' 6 (S₊∙ 3)) → fst read (fst S.first u) ≡ ST.map (_∘∙ v) u
      on-first = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f →
        cong (fst lower) (cong ∣_∣₂ (sym (suspend-composite-at 5 13 f v)))
          ∙ section ∣ f ∘∙ v ∣₂

      twice : (x : fst W.G) → pos 2 ℤ[ A ]· fst pre x ≡ X.1g
      twice = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f →
        sym (homPresℤ· (π'∘∙Hom 14 f) ∣ suspMap 13 v ∣₂ (pos 2))
          ∙ cong (fst (π'∘∙Hom 14 f)) (SevenAlgebra.source ∣ suspMap 13 v ∣₂)
          ∙ pres1 (snd (π'∘∙Hom 14 f))

      sign : (x : fst W.G) → fst read x ≡ Z.inv (fst read x)
      sign x = GroupTheory.invUniqueR Source
        (cong (fst read x Z.·_) (sym (Z.·IdR _)) ∙ sym (homPresℤ· lower (fst pre x) (pos 2))
          ∙ cong (fst lower) (twice x) ∙ pres1 (snd lower))

      value : (k : ℤ) (u : π' 6 (S₊∙ 3)) →
        GroupStr._·_ (snd W.G) (k ℤ[ W.G ]· Q) (fst S.first u) ≡ W.square →
        fst lower (term v) ≡ fst read (fst S.first u)
      value k u path = cong (fst read) (sym path)
        ∙ pres· (snd read) (k ℤ[ W.G ]· Q) (fst S.first u)
        ∙ cong (Z._· fst read (fst S.first u)) (homPresℤ· read Q k
          ∙ cong (k ℤ[ Source ]·_) on-hopf ∙ rUnitℤ· Source k)
        ∙ Z.·IdL _

  orient : ℤ → π' 6 (S₊∙ 3) → π' 6 (S₊∙ 3)
  orient (pos _) = L.inv
  orient (negsuc _) u = u

  abstract
    normalize : (k : ℤ) (u : π' 6 (S₊∙ 3)) → abs k ≡ 2 →
      k ℤ[ W.GΣ ]· fst W.E Q ≡ V.inv (fst E² u) →
      fst E² (orient k u) ≡ pos 2 ℤ[ W.GΣ ]· fst W.E Q
    normalize (pos k) u r z = presinv (snd E²) u ∙ sym z
        ∙ cong (λ j → pos j ℤ[ W.GΣ ]· fst W.E Q) r
    normalize (negsuc k) u r z = sym (GroupTheory.invInv W.GΣ (fst E² u)) ∙ cong V.inv
        (sym z ∙ ℤ·-negsuc W.GΣ k (fst W.E Q)
          ∙ cong (λ j → V.inv (pos j ℤ[ W.GΣ ]· fst W.E Q)) r)
        ∙ GroupTheory.invInv W.GΣ (pos 2 ℤ[ W.GΣ ]· fst W.E Q)

    value : (k : ℤ) (u : π' 6 (S₊∙ 3)) →
      GroupStr._·_ (snd W.G) (k ℤ[ W.G ]· Q) (fst S.first u) ≡ W.square →
      (v : Input) → fst lower (term v) ≡ ST.map (_∘∙ v) (orient k u)
    value (pos k) u t v = At.value v (pos k) u t ∙ At.sign v (fst S.first u)
         ∙ sym (presinv (snd (compGroupHom S.first (At.read v))) u) ∙ At.on-first v (L.inv u)
    value (negsuc k) u t v = At.value v (negsuc k) u t ∙ At.on-first v u

abstract
  d : π' 6 (S₊∙ 3)
  d = orient (fst coordinates) (fst (snd coordinates))

  equation : fst E² d ≡ pos 2 ℤ[ W.GΣ ]· fst W.E Q
  equation = normalize (fst coordinates) (fst (snd coordinates)) R.weight R.equation

  formula : (v : Input) → fst lower (term v) ≡ ST.map (_∘∙ v) d
  formula = value (fst coordinates) (fst (snd coordinates)) (snd (snd coordinates))
