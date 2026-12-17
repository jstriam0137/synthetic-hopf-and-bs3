{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuaternionicImage where

-- Precomposing by b : S¹⁴ → S⁷ need not be additive. Suspend once
-- before using 2Eq = E²v, and keep the first coordinate of Ev ∘ b
-- until the correction in the cyclic group has been made.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; idfun∙; ∘∙-idˡ)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ) renaming (_·_ to _*_)
open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎; abs·)
import Cubical.Data.Nat as Nat
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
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
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound; precompose-surjection; image-via)
open import HopfLiftDesuspension using (suspend-composite-at)
open import CyclicKernel using (module Relation)
open import UnstableClient using (fourteen-seven)
import UnstableQuaternion as Split
import StemSeven.JamesSuspension as S
import StemSeven.JamesDescent as J
import StemSeven.EtaPre as Pre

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

    orient : (j : ℤ) → abs j ≡ 2 → j ℤ[ W.GΣ ]· fst W.E Q ≡ V.inv (fst E² d₀) →
      isInIm E² (pos 2 ℤ[ W.GΣ ]· fst W.E Q)
    orient j p r with abs→⊎ j 2 p
    ... | inl e = T.∣ L.inv d₀ , presinv (snd E²) _ ∙ sym r
      ∙ cong (_ℤ[ W.GΣ ]· fst W.E Q) e ∣₁
    ... | inr e = T.∣ d₀ , sym (GroupTheory.invInv W.GΣ _) ∙ cong V.inv
      (sym r ∙ cong (_ℤ[ W.GΣ ]· fst W.E Q) e ∙ ℤ·-negsuc W.GΣ 1 (fst W.E Q))
      ∙ GroupTheory.invInv W.GΣ _ ∣₁

  module Result = Compute (fst coordinates) (fst (snd coordinates)) (snd (snd coordinates))

abstract
  twice : isInIm E² (pos 2 ℤ[ W.GΣ ]· fst W.E Q)
  twice = Result.orient (fst coordinates) Result.weight Result.equation

B = π'Gr 13 (S₊∙ 7)
D = π'Gr 12 (S₊∙ 3)
G = π'Gr 13 (S₊∙ 4)
F = π'Gr 14 (S₊∙ 5)
E₃ = suspMapπ'Hom {A = S₊∙ 3} 12
E₄ = suspMapπ'Hom {A = S₊∙ 4} 13
private
  module A = Split.Given q chart 12
  module U = GroupStr (snd B)
  module Y = GroupStr (snd D)
  module Z = GroupStr (snd F)
  module C = Chart 119 B fourteen-seven
  two = Torsion.scale B (π'-comm 12 {A = S₊∙ 7}) 2
  e = fst A.splitting
  top : GroupHom G B
  top = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv A.splitting))
    (fst , makeIsGroupHom (λ _ _ → refl))

  abstract
    tail : (d : fst D) → fst e (U.1g , d) ≡ fst E₃ d
    tail d = A.formula U.1g d ∙ cong (λ x → GroupStr._·_ (snd G) x (fst E₃ d)) (pres1 (snd A.post))
      ∙ GroupStr.·IdL (snd G) _

    -- For any endomorphism j of C₁₂₀ killing doubles, 2 − j has
    -- every even class in its image. Indeed j b = 60z, so take b + 30z.
    adjust : (j : GroupHom B B) → ((x : fst B) → isInKer j (fst two x)) →
      (b : fst B) → Σ[ y ∈ fst B ] fst two y ≡ fst j y U.· fst two b
    adjust j kill b = (r U.· b) , pres· (snd two) r b
      ∙ cong (U._· fst two b) (sym (multiply B z 2 30) ∙ snd sol
        ∙ sym (pres· (snd j) r b ∙ cong (U._· fst j b) vanish ∙ U.·IdL _))
      where
      sol : Σ[ x ∈ fst B ] pos 60 ℤ[ B ]· x ≡ fst j b
      sol = C.divide 1 60 refl (fst j b) (sym (homPresℤ· j b (pos 2)) ∙ kill b)
      z r : fst B
      z = fst sol
      r = pos 30 ℤ[ B ]· z
      vanish : isInKer j r
      vanish = cong (fst j) (multiply B z 2 15) ∙ kill (pos 15 ℤ[ B ]· z)

  module With (v : S₊∙ 6 →∙ S₊∙ 3)
    (p : fst E² ∣ v ∣₂ ≡ pos 2 ℤ[ W.GΣ ]· fst W.E Q) where
    u = π'∘∙Hom 13 (suspMap 5 v)
    j = compGroupHom u top
    s = compGroupHom A.post E₄
    t = compGroupHom E₃ E₄

    abstract
      vanishes : (b : fst B) → isInKer j (fst two b)
      vanishes b = T.rec (U.is-set _ _) (λ { (c , r) → cong (fst j) (sym r) ∙ on-susp c })
        (J.ToSeven.twice b)
        where
        on-susp : (c : π' 13 (S₊∙ 6)) → isInKer j (fst (suspMapπ'Hom {A = S₊∙ 6} 12) c)
        on-susp = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          cong (fst top) (sym (cong ∣_∣₂ (suspend-composite-at 5 12 v g))
            ∙ sym (tail ∣ v ∘∙ g ∣₂)) ∙ cong fst (retEq e _)

      after : (b : fst B) → fst s (fst two b) ≡ fst E₄ (fst u b)
      after = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        homPresℤ· s ∣ g ∣₂ (pos 2)
        ∙ cong (pos 2 ℤ[ F ]·_) (cong ∣_∣₂ (suspend-composite-at 6 13 q g))
        ∙ sym (homPresℤ· (Pre.With.At.by g (S₊∙ 5)) (fst W.E Q) (pos 2))
        ∙ cong (fst (Pre.With.At.by g (S₊∙ 5))) (sym p)
        ∙ sym (cong ∣_∣₂ (suspend-composite-at 6 13 (suspMap 5 v) g))

      reduce : (b : fst B) → isInIm t (fst s (fst two b))
      reduce b = T.∣ d , GroupTheory.·CancelL F (fst s (fst j y))
        (sym (pres· (snd E₄) _ _) ∙ cong (fst E₄) (sym (A.formula (fst j y) d)
          ∙ secEq e (fst u y)) ∙ sym (after y)
          ∙ cong (fst s) (snd step) ∙ pres· (snd s) _ _) ∣₁
        where
        step : Σ[ x ∈ fst B ] fst two x ≡ fst j x U.· fst two b
        step = adjust j vanishes b
        y : fst B
        y = fst step
        d : fst D
        d = snd (invEq e (fst u y))

abstract
  desuspend : (b : fst B) → isInIm (compGroupHom E₃ E₄)
    (fst E₄ (fst A.post (fst two b)))
  desuspend b = T.rec T.squash₁ (λ { (x , p) → choose x p }) twice
    where
    choose : (x : π' 6 (S₊∙ 3)) → fst E² x ≡ pos 2 ℤ[ W.GΣ ]· fst W.E Q →
      isInIm (compGroupHom E₃ E₄) (fst E₄ (fst A.post (fst two b)))
    choose = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
      (λ v p → With.reduce v p b)

-- The estimate is independent of the target and the map out of S⁵.
module Read {R : Group₀} (f : GroupHom F R) where
  private
    h = compGroupHom E₄ f
    out = compGroupHom (GroupEquiv→GroupHom A.splitting) h
    module Rel = Relation C.generator
      (λ b → pos (fst (invEq (fst fourteen-seven) b)) , C.generates b) out

    abstract
      killed : (d : fst D) → fst E₄ (fst E₃ d) ≡ fst E₄ (fst A.post (fst two C.generator)) →
        isInKer out (fst two C.generator , Y.inv d)
      killed d p = cong (fst h) (A.formula (fst two C.generator) (Y.inv d))
        ∙ cong (fst f) (pres· (snd E₄) _ _ ∙ cong (fst E₄ (fst A.post (fst two C.generator)) Z.·_) (presinv (snd (compGroupHom E₃ E₄)) d
          ∙ cong Z.inv p) ∙ Z.·InvR _) ∙ pres1 (snd f)

  abstract
    bound : (m : ℕ) → ImageBound m (fst (compGroupHom E₃ h)) →
      ImageBound (2 * m) (fst h)
    bound m small = precompose-surjection (fst h) (fst e)
      (λ x → T.∣ invEq e x , secEq e x ∣₁)
      (T.rec (isPropImageBound (2 * m) (fst out)) (λ { (d , p) →
        Rel.image 1 (Y.inv d) (killed d p) m
          (image-via Rel.tail (fst (compGroupHom E₃ h))
            (λ x → T.∣ x , cong (fst h) (sym (tail x)) ∣₁) small) })
        (desuspend C.generator))
