{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ExplicitThirdJamesCover where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; assoc; rCancel)
open import Cubical.Data.Sigma using (Σ-contractFstIso; Σ-cong-equiv-fst; Σ-cong-equiv-snd; ΣPathP)
open import Cubical.Data.Nat using (ℕ; suc; _·_; _+_; +-comm)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Join as J
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.James.Inductive.PushoutFormula as F
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedMerid)
import ThirdJamesBoundary as B
import ExplicitJamesDiskFaces as E
import JamesRimPrimaryLift as Public
import ThirdJamesFiniteNull as N
import ThirdJamesCharacteristicCover as K

private
  module Stage = B.Stage
  X = S₊∙ 2
  L = Path (S₊ 2) north south
  S = S₊ 1
  mer-connected = isConnectedMerid 0 {A = S₊∙ 1} (sphereConnected 1)

  module Step (n k : ℕ) (A : Type₀) (y : Stage.𝕁 (suc n))
    (v : A → fiber (I.incl {X∙ = X} {n = n}) y)
    (hv : isConnectedFun k v) (ha : isConnected k A) where
    module D = E.Face n south y
    module C = B.Extend n A y v
    plain staged : J.join S A → J.join L D.K
    plain = J.join→ merid v
    staged = J.join-commFun ∘ J.join→ v (idfun L) ∘ J.join-commFun ∘ J.join→ merid (idfun A)

    stages-agree : staged ≡ plain
    stages-agree = funExt λ { (J.inl z) → refl ; (J.inr z) → refl ; (J.push a b i) → refl }

    swap-conn : {R T : Type₀} (m : ℕ) → isConnectedFun m (J.join-commFun {A = R} {B = T})
    swap-conn m = isEquiv→isConnected _ (isoToIsEquiv J.join-comm) _
    join-conn : isConnectedFun (2 + k) plain
    join-conn = subst (isConnectedFun _) stages-agree
      (isConnectedComp _ _ _ (swap-conn _) (isConnectedComp _ _ _
        (subst (λ d → isConnectedFun d (J.join→ v (idfun L))) (+-comm k 2)
          (joinConnected k 2 hv (isConnectedPath 2 (sphereConnected 2) north south)))
        (isConnectedComp _ _ _ (swap-conn _) (joinConnected 2 k mer-connected ha))))

    cap = D.fill-face ∘ D.restore ∘ plain
    compare : cap ≡ C.characteristic
    compare = funExt λ { (J.inl a) → refl ; (J.inr b) → refl ;
      (J.push a b i) → λ j → D.fill-face (doubleCompPath≡compPath
        (D.Seam.tail (merid a) (v b)) (D.Seam.cross (merid a) (v b)) (D.Seam.head (merid a) (v b)) j i) }

    connected : isConnectedFun (2 + k) D.fill-face → isConnectedFun (2 + k) C.characteristic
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
  first-conn : isConnectedFun 2 first
  first-conn = isConnectedComp (fst correct) merid 2 (isEquiv→isConnected _ (snd correct) _) mer-connected

  module T₂ = Step 0 2 S c₁ first first-conn (sphereConnected 1)
  second-conn = T₂.connected (isConnectedFunSubtr 4 1 _ (E.fill-connected 0 south c₁))
  K₂ = J.join S S
  module T₃ = Step 1 4 K₂ (south I.∷ c₁) T₂.C.characteristic second-conn
    (isConnectedRetractFromIso 4 (IsoSphereJoin 1 1) (sphereConnected 3))
  last-conn = T₃.connected (isConnectedFunSubtr 6 1 _ (E.fill-connected 1 south (south I.∷ c₁)))
  domain = compIso (invIso (IsoSphereJoin 1 3)) (J.Iso→joinIso idIso (invIso (IsoSphereJoin 1 1)))

characteristic-connected : isConnectedFun 6 B.third-characteristic
characteristic-connected = isConnectedComp _ _ _ last-conn (isEquiv→isConnected _ (isoToIsEquiv domain) _)

private
  e = B.Two.C≃J₂
  e₂ = fst e (pt Public.stage)
  base₃ = I.incl e₂
  θ = B.third-attaching
  δ : (z : S₊ 5) → fst N.include (fst θ z) ≡ B.centre₃
  δ z = cong I.incl (secEq e (B.third-boundary z)) ∙ B.null-in-third-stage z
  p = cong (fst N.include) (snd θ)
  turn = sym (δ (ptSn 5)) ∙ p
  coords : fiber (I.incl {X∙ = X} {n = 2}) B.centre₃ ≃ typ K.LES.fib
  coords = compEquiv (Σ-cong-equiv-snd (λ t → compEquiv (compPathlEquiv (cong I.incl (secEq e t)))
    (compPathrEquiv turn))) (Σ-cong-equiv-fst (invEquiv e))

  actual : S₊ 5 → typ K.LES.fib
  actual z = fst θ z , δ z ∙ turn

  at-base : snd (actual (ptSn 5)) ≡ p
  at-base = assoc (δ (ptSn 5)) (sym (δ (ptSn 5))) p ∙ cong (_∙ p) (rCancel (δ (ptSn 5))) ∙ sym (lUnit p)

pointed-cover : S₊∙ 5 →∙ K.LES.fib
fst pointed-cover = actual
snd pointed-cover = ΣPathP (snd θ , subst
  (λ start → PathP (λ i → fst N.include (snd θ i) ≡ base₃) start refl)
  (sym at-base) (λ i j → fst N.include (snd θ (i ∨ j))))

pointed-cover-connected : isConnectedFun 6 (fst pointed-cover)
pointed-cover-connected = isConnectedComp (fst coords) B.third-characteristic 6
  (isEquiv→isConnected _ (snd coords) 6) characteristic-connected

project-cover : (fst , refl) ∘∙ pointed-cover ≡ B.third-attaching
project-cover = ΣPathP (refl , sym (rUnit (snd θ)))
