{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EnhancedDegrees where

-- The upper pair of the James chain has incidence ±5. In degree 22
-- after ten suspensions, its bottom sphere sees the third stable stem.
-- Since 25 ≡ 1 modulo 24, only the top sphere can contribute.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import StableStems.Range using (module Stem)
open import StemSeven.PairCollapse using (inc; collapse; module Under)
open import StemSeven.NineRunExcision using (up; module BM)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.JamesNine using (module Final)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.EtaPre using (module With)
open import StemSeven.Cyclic120 using (module Chart)
import StemSeven.MiddleDegree as M
import UnstableClient as U

abstract
  first : (k : ℕ) → Exponent 2 (Stem.G 1 k)
  first k = Chart.period 1 _ (compGroupEquiv {F = ℤGroup/ 2} {G = Stem.G 1 0} {H = Stem.G 1 k}
    (U.first 0) (Stem.stabilize 1 k))

  second : (k : ℕ) → Exponent 2 (Stem.G 2 k)
  second k = Chart.period 1 _ (compGroupEquiv {F = ℤGroup/ 2} {G = Stem.G 2 0} {H = Stem.G 2 k}
    (U.second-stem 0) (Stem.stabilize 2 k))

  third : (k : ℕ) → Exponent 24 (Stem.G 3 k)
  third k = Chart.period 23 _ (compGroupEquiv {F = ℤGroup/ 24} {G = Stem.G 3 0} {H = Stem.G 3 k}
    (U.third-stem 0) (Stem.stabilize 3 k))

  fourth : (k : ℕ) → Exponent 1 (Stem.G 4 k)
  fourth k _ = isContr→isProp (U.fourth-stem k) _ _

  fifth : (k : ℕ) → Exponent 1 (Stem.G 5 k)
  fifth k _ = isContr→isProp (U.fifth-stem k) _ _

  sixth : (k : ℕ) → Exponent 2 (Stem.G 6 k)
  sixth k = Chart.period 1 _ (U.sixth-stem k)

module On (e : Enhanced) where
  w : S₊ 9 → S₊ 9
  w = collapse ∘ Enhanced.a₉ e

  five : T.∥ Σ[ p ∈ w (ptSn 9) ≡ ptSn 9 ] M.Degree 8 (w , p) 5 ∥₁
  five = Final.degree-five (Enhanced.t e)

-- Iterated suspension preserves the absolute degree. Keeping the
-- unadjusted suspension as representative lets us use 'up' directly.
suspend-map : (k n : ℕ) → (S₊∙ (suc n) →∙ S₊∙ (suc n)) →
  (S₊∙ (suc (k + n)) →∙ S₊∙ (suc (k + n)))
suspend-map zero n f = f
suspend-map (suc k) n f = With.straight (suspend-map k n f)

private
  module Raise (n : ℕ) where
    X = S₊∙ (suc n)
    Y = S₊∙ (suc (suc n))
    E = suspMapπ'Hom {A = X} n

    identity : With.straight (idfun∙ X) ≡ idfun∙ Y
    identity i .fst north = north
    identity i .fst south = south
    identity i .fst (merid z j) = merid z j
    identity i .snd = refl

    abstract
      degree : (d : ℕ) (f : X →∙ X) → M.Degree n f d → M.Degree (suc n) (With.straight f) d
      degree _ f (a , h , p) = a , h , cong ST.∣_∣₂ (With.to-normal f) ∙ cong (fst E) p
        ∙ homPresℤ· E ST.∣ idfun∙ X ∣₂ a
        ∙ cong (a ℤ[ π'Gr (suc n) Y ]·_) (cong ST.∣_∣₂ (sym (With.to-normal (idfun∙ X)) ∙ identity))

abstract
  suspend-degree : (k n d : ℕ) (f : S₊∙ (suc n) →∙ S₊∙ (suc n)) →
    M.Degree n f d → M.Degree (k + n) (suspend-map k n f) d
  suspend-degree zero n d f p = p
  suspend-degree (suc k) n d f p =
    Raise.degree (k + n) d (suspend-map k n f) (suspend-degree k n d f p)

-- In the epimorphism range for suspension, postcomposition by a
-- self-map of absolute degree five squares to the identity whenever
-- the source group is killed by 24. Both signs work with no choice.
module DegreeFive (m r : ℕ) (c : 1 ≤ ((m + suc m) ∸ r)) where
  A = S₊∙ (suc (suc m))
  H = π'Gr (suc r) A
  private
    module B = GroupStr (snd H)

    abstract
      square : (x : fst H) → pos 24 ℤ[ H ]· x ≡ B.1g →
        pos 5 ℤ[ H ]· (pos 5 ℤ[ H ]· x) ≡ x
      square x p = sym (multiply H x 5 5) ∙ cong (x B.·_) p ∙ B.·IdR x

  module Map (f : A →∙ A) (deg : M.Degree (suc m) f 5) where
    post = π'∘∙Hom (suc r) f
    private
      d = fst deg
      a = fst (snd deg)
      p = snd (snd deg)
      abstract
        scale : (y : fst H) → fst post y ≡ d ℤ[ H ]· y
        scale = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          T.rec (ST.squash₂ _ _) (λ { (β , q) →
            let by = With.At.by β A in
            cong (fst post) (sym (cong ST.∣_∣₂ q))
              ∙ cong (fst by) p ∙ homPresℤ· by ST.∣ idfun∙ A ∣₂ d
              ∙ cong (d ℤ[ H ]·_) (cong ST.∣_∣₂ (∘∙-idʳ (suspMap r β) ∙ q)) })
            (isConnectedSuc→isSurjection {n = 0}
              (isConnectedFun≤ 1 _ _ c (isConnectedSuspMap r m)) v)

        signed : (z : ℤ) → abs z ≡ 5 → ((y : fst H) → fst post y ≡ z ℤ[ H ]· y) →
          (x : fst H) → pos 24 ℤ[ H ]· x ≡ B.1g → fst post (fst post x) ≡ x
        signed (pos n) h s x u =
          let t : (y : fst H) → fst post y ≡ pos 5 ℤ[ H ]· y
              t y = s y ∙ cong (λ j → pos j ℤ[ H ]· y) h
          in cong (fst post) (t x) ∙ t (pos 5 ℤ[ H ]· x) ∙ square x u
        signed (negsuc n) h s x u =
          let t : (y : fst H) → fst post y ≡ B.inv (pos 5 ℤ[ H ]· y)
              t y = s y ∙ ℤ·-negsuc H n y ∙ cong B.inv (cong (λ j → pos j ℤ[ H ]· y) h)
          in cong (fst post) (t x) ∙ IsGroupHom.presinv (snd post) (pos 5 ℤ[ H ]· x)
            ∙ cong B.inv (t (pos 5 ℤ[ H ]· x)) ∙ GroupTheory.invInv H _ ∙ square x u

    abstract
      involution : Exponent 24 H → (x : fst H) → fst post (fst post x) ≡ x
      involution ex x = signed d a scale x (ex x)

-- A surjective attaching map on π removes the bottom contribution
-- altogether. Thus a period on the quotient sphere is also a period
-- on the cofiber, with no extra factor from the bottom sphere.
module Bottom (m r : ℕ) (range : suc (suc r) ≤ (suc m + suc m))
  (f : S₊∙ (suc m) →∙ S₊∙ (suc m)) (onto : isSurjective (π'∘∙Hom r f)) where
  private
    a = fst f
    C = P.cofib∙ a
    G = π'Gr r C
    e = Under.sphere a
    project : C →∙ S₊∙ (suc (suc m))
    project = collapse , refl
    send = π'∘∙Hom r project
    module E = BM (suc m) (suc m) (suc r) (inc a) (sphereConnected (suc m))
      (inrConnected _ (λ _ → tt) a (isConnected→isConnectedFun _ (sphereConnected (suc m)))) range

    abstract
      base : north ≡ fst e (P.inl tt)
      base = merid (ptSn (suc m)) ∙ sym (Under.law a (P.inr (ptSn (suc m))))
        ∙ sym (cong (fst e) (P.push (ptSn (suc m))))

      via : (u : S₊∙ (suc r) →∙ C) (z : S₊ (suc r) → S₊ (suc m)) →
        inc a ∘ z ≡ fst u → ST.∣ u ∣₂ ≡ 1π' (suc r)
      via u z h = Tr.rec (ST.squash₂ _ _) (λ b →
        T.rec (ST.squash₂ _ _) (λ { (t , q) → by-lift b t q }) (onto ST.∣ (z , b) ∣₂))
        (fst (isConnectedPath 1 (isConnectedSubtr' m 2 (sphereConnected (suc m))) _ _))
        where
        by-lift : (b : z (ptSn (suc r)) ≡ ptSn (suc m)) (t : fst (π'Gr r (S₊∙ (suc m)))) →
          fst (π'∘∙Hom r f) t ≡ ST.∣ (z , b) ∣₂ → ST.∣ u ∣₂ ≡ 1π' (suc r)
        by-lift b = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ v p →
          T.rec (ST.squash₂ _ _) (λ q → cong ST.∣_∣₂ (constantPointed≡ u
            (sym h ∙ funExt λ x → cong P.inr (sym (cong (λ w → fst w x) q)) ∙ sym (P.push (fst v x)))))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = f ∘∙ v} {b = z , b}) p)

      kernel : (x : fst G) → fst send x ≡ 1π' (suc r) → x ≡ 1π' (suc r)
      kernel = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ u p →
        T.rec (ST.squash₂ _ _) (λ { (z , h) → via u z h }) (E.factor e (fst u)
          (T.map (λ q → funExt λ x → Under.law a (fst u x) ∙ cong (λ v → fst v x) q ∙ base)
            (Iso.fun (ST.PathIdTrunc₀Iso {a = project ∘∙ u} {b = const∙ _ _}) p)))

  abstract
    exponent : (k : ℕ) → Exponent k (π'Gr r (S₊∙ (suc (suc m)))) → Exponent k G
    exponent k ex x = kernel _ (homPresℤ· send x (pos k) ∙ ex _)

abstract
  five-pair : (e : Enhanced) → Exponent 2 (π'Gr 21 (P.cofib∙ (up 10 (collapse ∘ Enhanced.a₉ e))))
  five-pair e x = T.rec (ST.squash₂ _ _) (λ { (p , d) →
    let f = suspend-map 10 8 (On.w e , p)
        deg = suspend-degree 10 8 5 (On.w e , p) d
        twice = DegreeFive.Map.involution 17 20 (14 , refl) f deg (third 14)
    in Bottom.exponent 18 21 (15 , refl) f
      (λ y → T.∣ fst (π'∘∙Hom 21 f) y , twice y ∣₁) 2 (second 16) x })
    (On.five e)
