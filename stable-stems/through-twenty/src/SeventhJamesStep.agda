{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhJamesStep where

-- The fibre of J₂(S⁶) → ΩS⁷ has π₂₀ = C₂₄ and π₂₁ = 0.
-- Thus a ternary class lost on the previous diagonal forces
-- the reader to give a lifting square for multiplication by three.

open import Cubical.Foundations.Prelude

private module ThirdJamesLayer where
  -- The fibre of J₂(Sᵈ) → ΩSᵈ⁺¹ has a spherical approximation
  -- through degree 4d−3. Only the next James stage enters.

  open import Cubical.Foundations.Pointed
  import Cubical.HITs.James.Inductive.Base as I
  open import Cubical.Homotopy.Connected

  private module JamesLayer where
    -- The layer Jₙ → Jₙ₊₁ on Sᵈ has a spherical approximation
    -- S^((n+1)d−1) → fibre of connectivity (n+2)d−2.

    open import Cubical.Foundations.Function
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism
    open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    import Cubical.HITs.Join as J

    private module PolarTransition where
      -- The James transition fibre over a polar word, for every suspension
      -- sphere. Blakers–Massey compares it to the join of the preceding
      -- fibre and the loops of the new letter.

      open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
      open import Cubical.Data.Sigma
      open import Cubical.Data.Unit using (Unit; tt)
      open import Cubical.HITs.Susp using (north)
      import Cubical.HITs.Pushout as P
      open import Cubical.HITs.Pushout.PushoutProduct using (isConnected×̂)
      import Cubical.HITs.James.Inductive.PushoutFormula as Formula
      open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
      import HopfKernel.JamesStage as Cell

      module For (t : ℕ) where
        d = suc (suc t)
        module Stage = Cell.Cell.Stage (S₊∙ (suc t))

        module Transition (n : ℕ) (x : S₊ d) (y : Stage.𝕁 (suc n)) where
          private
            a = S₊∙ d
            Iₙ = I.incl {X∙ = a} {n = n}
            pre : Stage.𝕁 n → S₊ d × Stage.𝕁 n
            pre z = north , z
            l = Stage.f {n = n}
            r = Stage.g {n = n}
            pol : S₊ d × Stage.𝕁 (suc n)
            pol = x , y
            F : Stage.𝕁Push n → Type₀
            F t = l t ≡ pol
            K = fiber Iₙ y
            L = north ≡ x

            seam : Iso (Σ (Stage.𝕁 n) (λ z → F (P.inl (pre z)))) (K × L)
            Iso.fun seam (u , p) = (u , cong snd p) , cong fst p
            Iso.inv seam ((u , q) , p) = u , λ j → p j , q j
            Iso.sec seam _ = refl
            Iso.ret seam _ = refl

            side₁ : Iso (Σ (S₊ d × Stage.𝕁 n) (F ∘ P.inl)) K
            Iso.fun side₁ ((t , u) , p) = u , cong snd p
            Iso.inv side₁ (u , q) = (x , u) , λ j → x , q j
            Iso.sec side₁ _ = refl
            Iso.ret side₁ ((t , u) , p) i = (fst (p (~ i)) , u) , λ j → fst (p (~ i ∨ j)) , snd (p j)

            side₂ : Iso (Σ (Stage.𝕁 (suc n)) (F ∘ P.inr)) L
            Iso.fun side₂ (t , p) = cong fst p
            Iso.inv side₂ p = y , λ i → p i , y
            Iso.sec side₂ _ = refl
            Iso.ret side₂ (u , p) i = snd (p (~ i)) , λ j → fst (p j) , snd (p (~ i ∨ j))

            diagram = P.pushoutEquiv (P.PushoutΣL pre Iₙ F) (P.PushoutΣR pre Iₙ F)
              fst snd (isoToEquiv seam) (isoToEquiv side₁) (isoToEquiv side₂)
              refl (funExt λ { (u , p) → cong (cong fst) (transportRefl p) })

          face-equivalence : fiber l pol ≃ J.join (fiber Iₙ y) (north ≡ x)
          face-equivalence = compEquiv (P.ΣPushout≃PushoutΣ pre Iₙ F)
            (compEquiv diagram (J.joinPushout≃join K L))

          private
            k = (suc n) · d
            compose-left : Formula.leftMap' a ∘ fst (Formula.𝕁amesPush≃ a n) ≡ l
            compose-left = funExt λ { (P.inl z) → refl ; (P.inr z) → refl ; (P.push z i) → refl }

            left-connected : isConnectedFun (d + k) l
            left-connected = subst (isConnectedFun _) compose-left (isConnectedComp _ _ _
              (isConnected×̂ (isConnectedPoint d (sphereConnected d) north) (Stage.isConnectedIncl d (sphereConnected d) n))
              (isEquiv→isConnected _ (snd (Formula.𝕁amesPush≃ a n)) _))

            pre-connected : isConnectedFun d pre
            pre-connected (a , b) = isConnectedRetractFromIso d (iso
              (λ { (u , q) → cong fst q }) (λ p → b , λ j → p j , b)
              (λ p → refl) (λ { (u , q) i → snd (q (~ i)) , λ j → fst (q j) , snd (q (~ i ∨ j)) }))
              (isConnectedPath d (sphereConnected d) north a)

            right-connected : isConnectedFun (suc d) r
            right-connected = isConnectedFunCancel P.inr r d
              (inrConnected d pre Iₙ pre-connected) isConnectedId

            module BM = BlakersMassey□ l r (suc (t + k)) d left-connected right-connected
            dim = (suc (t + k)) + d

            group-dom : Iso (Σ[ v ∈ Stage.𝕁 (suc n) ] BM.fib× (pol , v)) (fiber l pol)
            Iso.fun group-dom (v , z , p , q) = z , p
            Iso.inv group-dom (z , p) = r z , z , p , refl
            Iso.sec group-dom _ = refl
            Iso.ret group-dom (v , z , p , q) i = q i , z , p , λ j → q (i ∧ j)

            group-cod : Iso (Σ[ v ∈ Stage.𝕁 (suc n) ] BM.PushoutGenPath× (pol , v))
              (fiber (I.incl {X∙ = a} {n = suc n}) (x I.∷ y))
            group-cod = Σ-cong-iso-snd λ v → compIso
              (congIso (invIso (P.IsoPushoutPushoutGen l r)))
              (compIso (iso sym sym (λ _ → refl) (λ _ → refl))
                (congIso (equivToIso (Formula.≃𝕁ames2+n a n))))

            escape′ : (v : Stage.𝕁 (suc n)) → BM.fib× (pol , v) → BM.PushoutGenPath× (pol , v)
            escape′ v = P.push
            escape = TotalFun escape′
            escape-connected : isConnectedFun dim escape
            escape-connected = FunConnected→TotalFunConnected escape′ dim (BM.BM-f-g.Excision pol)

          fill-transition : fiber l pol → fiber (I.incl {X∙ = a} {n = suc n}) (x I.∷ y)
          fill-transition = Iso.fun group-cod ∘ escape ∘ Iso.inv group-dom

          fill-connected : isConnectedFun (suc (t + ((suc n) · d)) + d) fill-transition
          fill-connected = isConnectedComp _ _ _
            (isEquiv→isConnected _ (isoToIsEquiv group-cod) _)
            (isConnectedComp _ _ _ escape-connected (isEquiv→isConnected _ (isoToIsEquiv (invIso group-dom)) _))

    open import Cubical.Foundations.Transport using (substEquiv)
    open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-contractFstIso)
    open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_)
    open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
    open import Cubical.HITs.Susp using (north; toSusp)
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Tactics.NatSolver using (solveℕ!)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as Tr

    module At (r : ℕ) where
      module P₀ = PolarTransition.For r
      module Stage = P₀.Stage
      d = suc (suc r)
      s = suc r
      a = S₊∙ d

      dim : ℕ → ℕ
      dim zero = s
      dim (suc n) = suc (dim n + s)

      height : ℕ → ℕ
      height n = (suc n · d) + r

      Fib : (n : ℕ) → Stage.𝕁 (suc n) → Type₀
      Fib n = fiber (I.incl {X∙ = a} {n = n})

      Axis : (n : ℕ) → Stage.𝕁 (suc n) → Type₀
      Axis n y = Σ[ v ∈ (S₊ (dim n) → Fib n y) ] isConnectedFun (height n) v

      private
        c₁ : Stage.𝕁 1
        c₁ = north I.∷ I.[]
        L = Path (S₊ d) north north
        coord₁ : Iso (Fib 0 c₁) L
        coord₁ = compIso (Σ-contractFstIso (I.[] , retEq Stage.𝕁₀≃Unit)) (congIso (equivToIso Stage.𝕁₁≃X))
        unit = toSusp (S₊∙ s)

        first : Axis 0 c₁
        first = Iso.inv coord₁ ∘ unit , isConnectedComp _ _ _
          (isEquiv→isConnected _ (isoToIsEquiv (invIso coord₁)) _)
          (subst (λ k → isConnectedFun k unit) solveℕ! (isConnectedσ r (sphereConnected s)))

        module Step (n : ℕ) (y : Stage.𝕁 (suc n)) (axis : Axis n y) where
          module P = P₀.Transition n north y
          B = Fib n y
          swap-connected : {A B : Type₀} (k : ℕ) → isConnectedFun k (J.join-commFun {A = A} {B = B})
          swap-connected k = isEquiv→isConnected _ (isoToIsEquiv J.join-comm) k
          left = J.join→ (fst axis) (idfun (S₊ s))
          right = J.join→ unit (idfun B)
          lift-both : J.join (S₊ (dim n)) (S₊ s) → J.join B L
          lift-both = J.join-commFun ∘ right ∘ J.join-commFun ∘ left

          abstract
            both : isConnectedFun (height (suc n)) lift-both
            both = isConnectedComp _ _ _ (swap-connected _)
              (isConnectedComp _ _ _
                (subst (λ k → isConnectedFun k right) solveℕ!
                  (joinConnected (s + s) (suc n · d) (isConnectedσ r (sphereConnected s))
                    (Stage.isConnectedIncl d (sphereConnected d) n y)))
                (isConnectedComp _ _ _ (swap-connected _)
                  (subst (λ k → isConnectedFun k left) solveℕ!
                    (joinConnected (height n) d (snd axis) (sphereConnected s)))))

          move = substEquiv (Fib (suc n)) (sym (I.unit y))
          cap = fst move ∘ P.fill-transition ∘ invEq P.face-equivalence ∘ lift-both
            ∘ Iso.inv (IsoSphereJoin (dim n) s)
          abstract
            advance : Axis (suc n) (I.incl y)
            advance = cap , isConnectedComp _ _ _ (isEquiv→isConnected _ (snd move) _)
              (isConnectedComp _ _ _ (isConnectedFun≤ _ _ _ (1 , solveℕ!) P.fill-connected)
                (isConnectedComp _ _ _ (isEquiv→isConnected _ (snd (invEquiv P.face-equivalence)) _)
                  (isConnectedComp _ _ _ both
                    (isEquiv→isConnected _ (isoToIsEquiv (invIso (IsoSphereJoin (dim n) s))) _))))

        onto : (n : ℕ) (y : Stage.𝕁 (suc n)) → T.∥ Fib n y ∥₁
        onto n y = Tr.rec T.squash₁ T.∣_∣₁ (fst
          (isConnectedSubtr 1 (suc (r + n · d)) (subst (λ m → isConnected m (Fib n y)) solveℕ! (Stage.isConnectedIncl d (sphereConnected d) n y))))

        abstract
          initial : (y : Stage.𝕁 1) → T.∥ Axis 0 y ∥₁
          initial y = T.map (λ { (v , p) → subst (Axis 0)
            (sym (I.unit I.[]) ∙ cong I.incl (retEq Stage.𝕁₀≃Unit v) ∙ p) first }) (onto 0 y)

      abstract
        layer : (n : ℕ) (y : Stage.𝕁 (suc n)) → T.∥ Axis n y ∥₁
        layer zero y = initial y
        layer (suc n) y = T.rec T.squash₁ (λ { (v , p) →
          T.map (λ u → subst (Axis (suc n)) p (Step.advance n v u)) (layer n v) }) (onto (suc n) y)

  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Equiv using (fiber; _≃_; compEquiv; invEquiv)
  open import Cubical.Foundations.Transport using (substEquiv)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-comm)
  open import Cubical.Data.Sigma using (Σ-cong-equiv-fst)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  open import Cubical.HITs.Sn.Properties using (sphereConnected)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.Truncation as Tr
  import Cubical.HITs.SequentialColimit as Colim
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Tactics.NatSolver using (solveℕ!)
  import StemSeven.JamesStage as Stage

  module At (r : ℕ) where
    module M = Stage.At r
    module Q = π'LES M.read
    module A = JamesLayer.At r
    dim = A.dim 2
    height = A.height 2
    Cover = Σ[ v ∈ (S₊∙ dim →∙ Q.fib) ] isConnectedFun height (fst v)

    private
      open M using (d; X; Y; stage; module J₂)
      module S = J₂.Stage
      two : isConnected 2 (fst X)
      two = isConnectedSubtr 2 (suc r) (subst (λ t → isConnected t (fst X))
        (+-comm 2 (suc r)) (sphereConnected d))
      module R = J₂.LoopComparison d (sphereConnected d) two
      into : typ stage → S.𝕁 3
      into = I.incl ∘ fst J₂.C≃J₂
      read : S.𝕁 3 → typ (Ω Y)
      read = fst R.∞≃Ω ∘ S.inl∞ d (sphereConnected d) 3
      c = into (pt stage)

      abstract
        same : read ∘ into ≡ fst M.read
        same = funExt λ z → cong (fst R.∞≃Ω) (sym (Colim.push (fst J₂.C≃J₂ z)))

        high : isConnectedFun (suc height) read
        high = isConnectedFun≤ (suc height) (4 · d) read (1 , solveℕ!)
          (isConnectedComp _ _ _ (isEquiv→isConnected _ (snd R.∞≃Ω) _)
            (S.isConnectedInl d (sphereConnected d) 3))

      chart : A.Fib 2 c ≃ fiber into c
      chart = invEquiv (Σ-cong-equiv-fst J₂.C≃J₂)
      before : fiber (read ∘ into) (read c) ≃ typ Q.fib
      before = compEquiv
        (substEquiv (λ h → fiber h (h (pt stage))) same)
        (substEquiv (fiber (fst M.read)) (snd M.read))

      pass : (z : typ stage) → into z ≡ c → read (into z) ≡ read c
      pass _ = cong read
      extend : A.Fib 2 c → typ Q.fib
      extend = fst before ∘ TotalFun pass ∘ fst chart

      abstract
        connected : isConnectedFun height extend
        connected = isConnectedComp _ _ _ (isEquiv→isConnected _ (snd before) _)
          (isConnectedComp _ _ _ (FunConnected→TotalFunConnected pass height
            (λ z → isConnectedCong height read high)) (isEquiv→isConnected _ (snd chart) _))

        simple : isConnected 2 (typ Q.fib)
        simple = isConnectedSubtr 2 (r + 2 · d)
          (subst (λ k → isConnected k (typ Q.fib)) solveℕ! (M.read-connected _))

    abstract
      cover : T.∥ Cover ∥₁
      cover = T.rec T.squash₁ (λ { (v , t) → Tr.rec T.squash₁
        (λ p → T.∣ ((extend ∘ v) , p) , isConnectedComp extend v height connected t ∣₁)
        (fst (isConnectedPath 1 simple (extend (v (pt (S₊∙ dim)))) (pt Q.fib))) }) (A.layer 2 c)

open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; BijectionIso; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv;
  compGroupHom; compGroupEquiv; GroupIso→GroupEquiv; GroupIso→GroupHom)
open import StemSeven.TorsionTransfer using (inverse)
open import ThreeByThree using (send; Period; Reflects)
open import ChosenCharts using (C)
open import MultipleLift using (Divides; module By)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
import JamesPrimeStep

import CubicBoundaryTransfer as B
open IsGroupHom

module A = JamesPrimeStep.At 4 18
private module T₀ = ThirdJamesLayer.At 4
module Q = T₀.Q
X = π'Gr 19 Q.fib
Y = π'Gr 20 Q.fib

private
  module L = A.L
  module H = A.H
  module R = By 3
  module U = B.Exact (π'-comm 19 {A = A.M.stage}) (Q.fib→A 20) (Q.A→B 20)
    (Q.B→fib 19) (Q.fib→A 19) (Q.Ker-A→B⊂Im-fib→A 20)
    (Q.Ker-B→fib⊂Im-A→B 19) (Q.Im-A→B⊂Ker-B→fib 19)
    (Q.Im-B→fib⊂Ker-fib→A 19)

abstract
  twenty : T.∥ GroupEquiv (π'Gr 19 (S₊∙ 17)) X ∥₁
  twenty = T.map (λ { (v , t) → BijectionIsoToGroupEquiv
    (record { fun = π'∘∙Hom 19 v ; inj = post-injective 19 v t
            ; surj = post-surjective 19 v (isConnectedFunSubtr 21 1 _ t) }) }) T₀.cover

  twenty-one : isContr (π' 21 (S₊∙ 17)) → isContr (fst Y)
  twenty-one c = 1π' 21 , λ x → T.rec (S.squash₂ _ _) (λ { (v , t) →
    T.rec (S.squash₂ _ _) (λ { (a , p) → sym (pres1 (snd (π'∘∙Hom 20 v)))
      ∙ cong (fst (π'∘∙Hom 20 v)) (isContr→isProp c _ a) ∙ p })
      (post-surjective 20 v t x) }) T₀.cover

module Lost (z : fst A.D) (t : Period 3 A.D z) (nz : ¬ (z ≡ 1π' 19))
    (lost : isInKer A.E² z) (detect : Reflects 3 A.low) where
  u = fst A.low z

  abstract
    hit : isInIm (Q.fib→A 19) u
    hit = Q.Ker-A→B⊂Im-fib→A 19 u
      (isoFunInjective (fst L.adj) _ _ (L.realize-bottom (fst A.first z)
        ∙ lost ∙ sym (pres1 (snd L.adj))))

    reflect : GroupEquiv (C 24) (π'Gr 19 (S₊∙ 17)) → Reflects 3 (Q.fib→A 19)
    reflect chart x p h = T.rec (S.squash₂ _ _) (λ e →
      B.Cyclic.reflect (Q.fib→A 19) 23 8 refl (inverse 3 8 2 5 refl)
        (compGroupEquiv chart e) u (send {n = 3} A.low z t)
        (λ r → nz (detect z t r)) hit x p h) twenty

    square : GroupEquiv (C 24) (π'Gr 19 (S₊∙ 17)) → isContr (π' 21 (S₊∙ 17)) →
      Divides 3 A.high → Divides 3 A.step
    square chart c entrance = R.identify (compGroupHom A.high H.realize) A.step
      (λ x → H.realize-bottom (fst A.next x)) (R.compose A.high H.realize entrance
        (R.compose (Q.A→B 20) (GroupIso→GroupHom H.adj)
          (U.divide 1 (inverse 1 3 1 2 refl) (λ x → isContr→isProp (twenty-one c) _ _)
            (reflect chart)) (R.equivalence (GroupIso→GroupEquiv H.adj))))
