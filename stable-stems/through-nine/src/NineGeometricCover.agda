{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
-- The ninth stem needs the third-stage cover two degrees beyond its
-- earlier use. Retain the full Freudenthal bound for S³ in each join.
module NineGeometricCover where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
import Cubical.HITs.Join as J
import Cubical.HITs.James.Inductive.Base as I

private
  module JamesTransition where
    open import Cubical.Foundations.Function
    open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
    open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
    open import Cubical.Data.Sigma
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (north)
    import Cubical.HITs.Pushout as P
    open import Cubical.HITs.Pushout.PushoutProduct using (isConnected×̂)
    import Cubical.HITs.James.Inductive.PushoutFormula as Formula
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
    open import StemSeven.JamesBoundary using (module Stage)

    module Transition (n : ℕ) (x : S₊ 4) (y : Stage.𝕁 (suc n)) where
      private
        a = S₊∙ 4
        Iₙ = I.incl {X∙ = a} {n = n}
        pre : Stage.𝕁 n → S₊ 4 × Stage.𝕁 n
        pre z = north , z
        l = Stage.f {n = n}
        r = Stage.g {n = n}
        pol : S₊ 4 × Stage.𝕁 (suc n)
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

        side₁ : Iso (Σ (S₊ 4 × Stage.𝕁 n) (F ∘ P.inl)) K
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
        k = (suc n) · 4
        compose-left : Formula.leftMap' a ∘ fst (Formula.𝕁amesPush≃ a n) ≡ l
        compose-left = funExt λ { (P.inl z) → refl ; (P.inr z) → refl ; (P.push z i) → refl }

        left-connected : isConnectedFun (4 + k) l
        left-connected = subst (isConnectedFun _) compose-left (isConnectedComp _ _ _
          (isConnected×̂ (isConnectedPoint 4 (sphereConnected 4) north) (Stage.isConnectedIncl 4 (sphereConnected 4) n))
          (isEquiv→isConnected _ (snd (Formula.𝕁amesPush≃ a n)) _))

        pre-connected : isConnectedFun 4 pre
        pre-connected (a , b) = isConnectedRetractFromIso 4 (iso
          (λ { (u , q) → cong fst q }) (λ p → b , λ j → p j , b)
          (λ p → refl) (λ { (u , q) i → snd (q (~ i)) , λ j → fst (q j) , snd (q (~ i ∨ j)) }))
          (isConnectedPath 4 (sphereConnected 4) north a)

        right-connected : isConnectedFun 5 r
        right-connected = isConnectedFunCancel P.inr r 4
          (inrConnected 4 pre Iₙ pre-connected) isConnectedId

        module BM = BlakersMassey□ l r (3 + k) 4 left-connected right-connected
        dim = (3 + k) + 4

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

      fill-connected : isConnectedFun ((3 + ((suc n) · 4)) + 4) fill-transition
      fill-connected = isConnectedComp _ _ _
        (isEquiv→isConnected _ (isoToIsEquiv group-cod) _)
        (isConnectedComp _ _ _ escape-connected (isEquiv→isConnected _ (isoToIsEquiv (invIso group-dom)) _))

private
  module JamesDisk where
    open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; rUnit)
    open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (north)
    import Cubical.HITs.James.Inductive.PushoutFormula as F
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Connected using (isConnectedFun)
    open import StemSeven.JamesBoundary using (module Stage)
    open JamesTransition using (module Transition)

    private
      X = S₊∙ 4

    module Face (n : ℕ) (x : S₊ 4) (y : Stage.𝕁 (suc n)) where
      K = fiber (I.incl {X∙ = X} {n = n}) y
      L = Path (S₊ 4) north x
      D = fiber (Stage.f {n = n}) (x , y)

      strip : D → J.join L K
      strip (P.inl (t , u) , p) = J.inr (u , cong snd p)
      strip (P.inr v , p) = J.inl (cong fst p)
      strip (P.push u i , p) = J.push (cong fst p) (u , cong snd p) (~ i)

      outer : L → D
      outer h = P.inr y , λ j → h j , y
      inner : K → D
      inner b = P.inl (x , fst b) , λ j → x , snd b j

      module Seam (h : L) (b : K) where
        u = fst b
        d = snd b
        l r : D
        l = P.inr (I.incl u) , λ j → h j , d j
        r = P.inl (north , u) , λ j → h j , d j
        tail : outer h ≡ l
        tail i = P.inr (d (~ i)) , λ j → h j , d (~ i ∨ j)
        cross : l ≡ r
        cross i = P.push u (~ i) , λ j → h j , d j
        head : r ≡ inner b
        head i = P.inl (h i , u) , λ j → h (i ∨ j) , d j

      restore : J.join L K → D
      restore (J.inl h) = outer h
      restore (J.inr b) = inner b
      restore (J.push h b i) = (Seam.tail h b ∙∙ Seam.cross h b ∙∙ Seam.head h b) i

      strip-restore : (z : J.join L K) → strip (restore z) ≡ z
      strip-restore (J.inl h) = refl
      strip-restore (J.inr b) = refl
      strip-restore (J.push h b i) j = (cong-∙∙ strip (Seam.tail h b) (Seam.cross h b) (Seam.head h b)
        ∙ (λ k → doubleCompPath-filler refl (J.push h b) refl (~ k))) j i

      restore-strip : (z : D) → restore (strip z) ≡ z
      restore-strip (P.inl (t , u) , p) j =
        P.inl (fst (p (~ j)) , u) , λ k → fst (p (~ j ∨ k)) , snd (p k)
      restore-strip (P.inr v , p) j =
        P.inr (snd (p (~ j))) , λ k → fst (p k) , snd (p (~ j ∨ k))
      restore-strip (P.push u i , p) j = doubleCompPath-filler
        (Seam.tail h b) (Seam.cross h b) (Seam.head h b) (~ j) (~ i)
        where h = cong fst p
              b = u , cong snd p

      faces : Iso (J.join L K) D
      faces = iso restore strip restore-strip strip-restore

      fill-face : D → fiber (I.incl {X∙ = X} {n = suc n}) (x I.∷ y)
      fill-face (u , p) = Stage.g u ,
        cong (F.PushMap X) (sym (P.push u)) ∙ cong (λ t → fst t I.∷ snd t) p

    -- The BM map reads the same square after flattening the pushout. Its
    -- additional paths around the two constant edges contract explicitly.
    fill-agrees : (n : ℕ) (b : S₊ 4 × Stage.𝕁 (suc n)) (u : Stage.𝕁Push n)
      (p : Stage.f u ≡ b) →
      Transition.fill-transition n (fst b) (snd b) (u , p) ≡ Face.fill-face n (fst b) (snd b) (u , p)
    fill-agrees n b u = J (λ b p → Transition.fill-transition n (fst b) (snd b) (u , p)
      ≡ Face.fill-face n (fst b) (snd b) (u , p)) at-zero
      where
      at-zero : Transition.fill-transition n (fst (Stage.f u)) (snd (Stage.f u)) (u , refl)
        ≡ Face.fill-face n (fst (Stage.f u)) (snd (Stage.f u)) (u , refl)
      at-zero = cong (Stage.g u ,_)
        (cong (λ t → cong (F.PushMap X) (sym t)) (λ j → doubleCompPath-filler refl (P.push u) refl (~ j))
         ∙ rUnit (cong (F.PushMap X) (sym (P.push u))))

    fill-connected : (n : ℕ) (x : S₊ 4) (y : Stage.𝕁 (suc n)) →
      isConnectedFun ((3 + ((suc n) · 4)) + 4) (Face.fill-face n x y)
    fill-connected n x y = subst (isConnectedFun _) (funExt λ { (u , p) → fill-agrees n _ u p })
      (Transition.fill-connected n x y)

open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; assoc; rCancel)
open import Cubical.Data.Sigma using (Σ-contractFstIso; Σ-cong-equiv-fst; Σ-cong-equiv-snd; ΣPathP)
open import Cubical.Data.Nat using (ℕ; suc; _·_; _+_; +-comm)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.James.Inductive.PushoutFormula as F
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedMerid)
import StemSeven.JamesBoundary as B

import StemSeven.JamesReading as Public
import StemSeven.JamesFiniteNull as N
open import Cubical.Homotopy.Group.LES using (module π'LES)
module K where
  module LES = π'LES N.include

private
  module Stage = B.Stage
  X = S₊∙ 4
  L = Path (S₊ 4) north south
  S = S₊ 3
  mer-connected = isConnectedMerid 2 {A = S₊∙ 3} (sphereConnected 3)

  module Step (n k : ℕ) (A : Type₀) (y : Stage.𝕁 (suc n))
    (v : A → fiber (I.incl {X∙ = X} {n = n}) y)
    (hv : isConnectedFun (2 + k) v) (ha : isConnected k A) where
    module D = JamesDisk.Face n south y
    module C = B.Extend n A y v
    plain staged : J.join S A → J.join L D.K
    plain = J.join→ merid v
    staged = J.join-commFun ∘ J.join→ v (idfun L) ∘ J.join-commFun ∘ J.join→ merid (idfun A)

    stages-agree : staged ≡ plain
    stages-agree = funExt λ { (J.inl z) → refl ; (J.inr z) → refl ; (J.push a b i) → refl }

    swap-conn : {R T : Type₀} (m : ℕ) → isConnectedFun m (J.join-commFun {A = R} {B = T})
    swap-conn m = isEquiv→isConnected _ (isoToIsEquiv J.join-comm) _
    join-conn : isConnectedFun (6 + k) plain
    join-conn = subst (isConnectedFun _) stages-agree
      (isConnectedComp _ _ _ (swap-conn _) (isConnectedComp _ _ _
        (subst (λ d → isConnectedFun d (J.join→ v (idfun L))) (+-comm (2 + k) 4)
          (joinConnected (2 + k) 4 hv (isConnectedPath 4 (sphereConnected 4) north south)))
        (isConnectedComp _ _ _ (swap-conn _) (joinConnected 6 k mer-connected ha))))

    cap = D.fill-face ∘ D.restore ∘ plain
    compare : cap ≡ C.characteristic
    compare = funExt λ { (J.inl a) → refl ; (J.inr b) → refl ;
      (J.push a b i) → λ j → D.fill-face (doubleCompPath≡compPath
        (D.Seam.tail (merid a) (v b)) (D.Seam.cross (merid a) (v b)) (D.Seam.head (merid a) (v b)) j i) }

    connected : isConnectedFun (6 + k) D.fill-face → isConnectedFun (6 + k) C.characteristic
    connected h = subst (isConnectedFun _) compare (isConnectedComp _ _ _ h
      (isConnectedComp _ _ _ (isEquiv→isConnected _ (isoToIsEquiv D.faces) _) join-conn))

  c₁ = south I.∷ I.[] {X∙ = X}
  first : S → fiber (I.incl {X∙ = X} {n = 0}) c₁
  first z = I.[] , I.unit I.[] ∙ cong (λ x → x I.∷ I.[] {X∙ = X}) (merid z)

  private
    to-one : L ≃ Path (Stage.𝕁 1) (north I.∷ I.[]) c₁
    to-one = isoToEquiv (congIso (equivToIso (F.≃𝕁ames1 X)))
    correct : L ≃ fiber (I.incl {X∙ = X} {n = 0}) c₁
    correct = compEquiv to-one (compEquiv (compPathlEquiv (I.unit I.[]))
      (isoToEquiv (invIso (Σ-contractFstIso (I.[] , retEq Stage.𝕁₀≃Unit)))))
  first-conn : isConnectedFun 6 first
  first-conn = isConnectedComp (fst correct) merid 6 (isEquiv→isConnected _ (snd correct) _) mer-connected

  module T₂ = Step 0 4 S c₁ first first-conn (sphereConnected 3)
  second-conn = T₂.connected (isConnectedFunSubtr 10 1 _ (JamesDisk.fill-connected 0 south c₁))
  K₂ = J.join S S
  module T₃ = Step 1 8 K₂ (south I.∷ c₁) T₂.C.characteristic second-conn
    (isConnectedRetractFromIso 8 (IsoSphereJoin 3 3) (sphereConnected 7))
  last-conn = T₃.connected (isConnectedFunSubtr 14 1 _ (JamesDisk.fill-connected 1 south (south I.∷ c₁)))
  domain = compIso (invIso (IsoSphereJoin 3 7)) (J.Iso→joinIso idIso (invIso (IsoSphereJoin 3 3)))

characteristic-connected : isConnectedFun 14 B.third-characteristic
characteristic-connected = isConnectedComp _ _ _ last-conn (isEquiv→isConnected _ (isoToIsEquiv domain) _)

private
  e = B.Two.C≃J₂
  e₂ = fst e (pt Public.stage)
  base₃ = I.incl e₂
  θ = B.third-attaching
  δ : (z : S₊ 11) → fst N.include (fst θ z) ≡ B.centre₃
  δ z = cong I.incl (secEq e (B.third-boundary z)) ∙ B.null-in-third-stage z
  p = cong (fst N.include) (snd θ)
  turn = sym (δ (ptSn 11)) ∙ p
  coords : fiber (I.incl {X∙ = X} {n = 2}) B.centre₃ ≃ typ K.LES.fib
  coords = compEquiv (Σ-cong-equiv-snd (λ t → compEquiv (compPathlEquiv (cong I.incl (secEq e t)))
    (compPathrEquiv turn))) (Σ-cong-equiv-fst (invEquiv e))

  actual : S₊ 11 → typ K.LES.fib
  actual z = fst θ z , δ z ∙ turn

  at-base : snd (actual (ptSn 11)) ≡ p
  at-base = assoc (δ (ptSn 11)) (sym (δ (ptSn 11))) p ∙ cong (_∙ p) (rCancel (δ (ptSn 11))) ∙ sym (lUnit p)

pointed-cover : S₊∙ 11 →∙ K.LES.fib
fst pointed-cover = actual
snd pointed-cover = ΣPathP (snd θ , subst
  (λ start → PathP (λ i → fst N.include (snd θ i) ≡ base₃) start refl)
  (sym at-base) (λ i j → fst N.include (snd θ (i ∨ j))))

pointed-cover-connected : isConnectedFun 14 (fst pointed-cover)
pointed-cover-connected = isConnectedComp (fst coords) B.third-characteristic 14
  (isEquiv→isConnected _ (snd coords) 14) characteristic-connected

project-cover : (fst , refl) ∘∙ pointed-cover ≡ B.third-attaching
project-cover = ΣPathP (refl , sym (rUnit (snd θ)))
